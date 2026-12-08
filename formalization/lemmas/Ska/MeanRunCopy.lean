import lemmas.Ska.MeanRun

/-!
# `MI` at the merge of `+copy` (track W28n)

The merge of `+copy` per label is `RunTreeFrame.lean`'s `joins_copyLazyL`: every entry of the merged tree
is one of the two trees' or, at its label, a join of one of each (`JoinSure`).  At `MI`:
* `Quiet` (no need, no looks: `MeanRunCheck`'s `isBuntS`), **`meanSureAt_join`** (the join law: at a label
  where one side is quiet the join keeps `MeanSureAt`; a root that an op defines or the entry's `req` holds
  needs nothing).
* **`CopyOneSide s Ls`**: at every live `%mean` key and root that no op defines and its `req` does not hold,
  no two of the trees `Ls` have a non-quiet entry there (W28m's gate `cpB` mode 1, EXECUTED at every `+copy`
  of the run: `checks/Ska/MeanRunCheck.lean`).  It does NOT follow from `DI ∧ MI`: neither family relates the
  labels of two trees of one element (report W28n, section 3).
* **`mi_copy`**: `hcopy` at a state where `CopyOneSide` holds of the goal's tree and the first rider;
  **`copyOneSide_copy`** (`CopyOneSide` of the merged tree and the rest after a `+copy`), **`mi_copyAll`**.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

theorem toList_uni_nil {a b : S} (ha : HoonSet.toList a = []) (hb : HoonSet.toList b = []) :
    HoonSet.toList (HoonSet.uni a b) = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun y hy => by
    rcases (HoonSet.mem_uni a b y).mp hy with h | h
    · rw [ha] at h; cases h
    · rw [hb] at h; cases h

theorem copyNeed_none_left (n : Need) (ops : List Pole) (g : Comp.Gen Map) :
    copyNeed Need.none n ops g = some ((n, ops), g) := rfl

theorem copyNeed_none_right (n : Need) (ops : List Pole) (g : Comp.Gen Map) :
    copyNeed n Need.none ops g = some ((n, ops), g) := by
  cases n <;> rfl

/-- **The join law of `MeanSureAt` at one label**: where one side is quiet at every live `%mean` key's root
that no op defined before the step (`g`) and the entry's `req` does not hold, the join keeps the clause. -/
theorem meanSureAt_join {g g' : Comp.Gen Map} {sf : Map SoftCall} {k : Nat} {s1 s2 s : Sure S} (hk : TieKeep g g')
    (h1 : MeanSureAt g' sf k s1) (h2 : MeanSureAt g' sf k s2) (hj : JoinSure (Map := Map) s1 s2 s)
    (hq : ∀ c, HoonMap.get sf k = some c → c.kin = 2 → c.head ≠ k → ∀ r, NRoot c.ned r → ¬ OpDefd g.blocks r →
      r ∉ reqRegsC c → Quiet s1 ∨ Quiet s2) : MeanSureAt g' sf k s := by
  intro c hc hkin hh r hr
  by_cases hd : OpDefd g'.blocks r
  · exact Or.inr (Or.inr hd)
  by_cases hq' : r ∈ reqRegsC c
  · exact Or.inr (Or.inl hq')
  obtain ⟨g0, g1, ops, hc', hl⟩ := hj
  have only : ∀ s0 : Sure S, MeanSureAt g' sf k s0 → SureRoot s0 r := fun s0 h0 =>
    (h0 c hc hkin hh r hr).resolve_right fun h => h.elim hq' hd
  rcases hq c hc hkin hh r hr (fun h => hd (hk.ops r h)) hq' with q | q
  · rw [q.1, copyNeed_none_left] at hc'
    simp only [Option.some.injEq, Prod.mk.injEq] at hc'
    obtain ⟨⟨hn, -⟩, -⟩ := hc'
    have R2 := only s2 h2
    exact Or.inl ⟨hn ▸ R2.1, by rw [hl]; exact toList_uni_nil q.2 R2.2⟩
  · rw [q.1, copyNeed_none_right] at hc'
    simp only [Option.some.injEq, Prod.mk.injEq] at hc'
    obtain ⟨⟨hn, -⟩, -⟩ := hc'
    have R1 := only s1 h1
    exact Or.inl ⟨hn ▸ R1.1, by rw [hl]; exact toList_uni_nil R1.2 q.2⟩

/-- **`CopyOneSide`** (W28m's gate `cpB` mode 1, EXECUTED at every `+copy` of the run): at every live `%mean`
key `k` and each root `r` of its need that no op defines and its own `req` does not hold, no two of the trees
`Ls` have a non-quiet entry (below the root) at `k`. -/
def CopyOneSide (s : GenSf Map) (Ls : List (Lazy S)) : Prop :=
  ∀ k c, HoonMap.get s.soft k = some c → c.kin = 2 → c.head ≠ k → ∀ r, NRoot c.ned r → ¬ OpDefd s.g.blocks r →
    r ∉ reqRegsC c → Ls.Pairwise fun a b => ∀ l ∈ entries a, ∀ m ∈ entries b, l.1 = k → m.1 = k →
      Quiet l.2.sure ∨ Quiet m.2.sure

/-- **No live `%mean` key at the label `k`** (track W28p): every `%mean` entry keyed at `k` after its
`+soft-bond` has each root of its need defined by an op or in its own `req`.  Neither the tree clause nor
`CopyOneSide` reads an entry at such a label. -/
def NotLive (s : GenSf Map) (k : Nat) : Prop :=
  ∀ c, HoonMap.get s.soft k = some c → c.kin = 2 → c.head ≠ k → ∀ r, NRoot c.ned r →
    OpDefd s.g.blocks r ∨ r ∈ reqRegsC c

/-- **The tree clause at a label no live key is at**, after a step that keeps the op definitions. -/
theorem notLive_mean {s : GenSf Map} {g' : Comp.Gen Map} {k : Nat} (h : NotLive s k) (hk : TieKeep s.g g')
    (sur : Sure S) : MeanSureAt g' s.soft k sur :=
  fun c hc hkin hh r hr => Or.inr ((h c hc hkin hh r hr).elim (fun d => Or.inr (hk.ops r d)) Or.inl)

theorem NotLive.mono {s s' : GenSf Map} {k : Nat} (h : NotLive s k) (hk : TieKeep s.g s'.g) (hs : SoftMono s.soft s'.soft) :
    NotLive s' k :=
  fun c hc hkin hh r hr => by
    obtain ⟨c0, h0, ek, eh, en, er⟩ := hs k c hc
    exact (h c0 h0 (ek.symm.trans hkin) (fun e => hh (eh.trans e)) r (by rw [← en]; exact hr)).imp (hk.ops r)
      (reqRegsC_mono er)

/-- **No live key from `bo` on** (`MI.klt`). -/
theorem MI.notLive_fresh {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (D : MI Gs s) {k : Nat} (hk : s.g.bo ≤ k) :
    NotLive s k :=
  fun c hc _ hh => absurd (D.klt k c hc hh) (Nat.not_lt.mpr hk)

/-- **`hcopy` at `MI`** where `CopyOneSide` holds of the goal's tree and the first rider: the merged tree's
root and the riders' roots are at the fresh hop `bo`, its other entries are old or joins (`joins_copyLazyL`,
`meanSureAt_join`). -/
theorem mi_copy {Γ : Type} (first : NextL S) (second : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hn : NoA first.th) (s : GenSf Map) (x : NextL S) (s' : GenSf Map) (e : liftS (copyL first second) s = some (x, s'))
    (D : MI ((first.goal, second :: R, γ) :: Gs) s) (hC : CopyOneSide s [first.laz, second])
    (hU : LabUniq first.laz ∧ LabUniq second) : MI ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have T := (nc_copyL first second hn).tg s.g x g' D.lab e'
  have F := (nc_copyL first second hn).fnj s.g x g' D.lab e'
  have D' : MI ((first.goal, second :: R, γ) :: Gs) ⟨g', s.soft⟩ :=
    D.frame T F.2.1 F.1 fun e1 he1 p hp => Or.inl ⟨e1, he1, hp⟩
  have e2 := e'
  unfold copyL at e2
  obtain ⟨o, g1, ho, e2⟩ := bind_some e2
  obtain ⟨laz, g2, hc, e2⟩ := bind_some e2
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨rfl, hg⟩ := e2
  rw [hg] at hc
  rw [emit_apply] at ho
  simp only [Option.some.injEq, Prod.mk.injEq] at ho
  obtain ⟨rfl, rfl⟩ := ho
  have hent : ∀ l ∈ first.laz :: second :: R, ∀ p ∈ entries l, MeanSureAt g' s.soft p.1 p.2.sure := fun l hl p hp =>
    D'.tree _ (List.mem_cons_self ..) p (by
      rw [show first.goal = CGoalL.next first.laz first.th from rfl, elEs_nextF, fEs]
      exact List.mem_flatMap.mpr ⟨l, hl, List.mem_cons_of_mem _ hp⟩)
  have hfr : ∀ sur : Sure S, MeanSureAt g' s.soft s.g.bo sur := D.fresh (Nat.le_refl _)
  have hside : ∀ (l0 : Lazy S), l0 ∈ first.laz :: second :: R →
      AllE (MeanSureAt g' s.soft) ((s.g.bo, l0) :: entries l0) := fun l0 hl0 q hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hfr _
    · exact hent l0 hl0 q hq
  have hlt : s.g.bo < g'.bo := Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (FreshNJ.ofQM (qm_copyLazyL _ _ _) _ _ _ (labLt_emitted _ D.lab) hc).1
  have DL := MI.entLt (laz := first.laz) (th := first.th) (R := second :: R) D F.1
  have LC := lab_copyL (Q := (· < g'.bo)) e' hU.1 hU.2 (DL _ (List.mem_cons_self ..))
    (DL _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hlab : ∀ p ∈ elEs ((CGoalL.next laz (jmp0 s.g.bo), R, γ) : GEl S Γ), p.1 < g'.bo :=
    elEs_nextLt hlt fun l hl q hq => by
      rcases List.mem_cons.mp hl with rfl | hl
      · exact LC.2 q hq
      · exact DL l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl)) q hq
  refine D'.top (fun p hp => ?_) hlab
  rw [show (⟨laz, jmp0 s.g.bo⟩ : NextL S).goal = CGoalL.next laz (jmp0 s.g.bo) from rfl, elEs_nextF, fEs] at hp
  obtain ⟨l, hl, hpl⟩ := List.mem_flatMap.mp hp
  rcases List.mem_cons.mp hpl with rfl | hpe
  · exact hfr _
  rcases List.mem_cons.mp hl with rfl | hl
  · refine allE_joins (joins_copyLazyL s.g.bo first.laz second _ _ _ hU.1 hU.2 hc)
      (hside _ (List.mem_cons_self ..)) (hside _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (fun k l1 m1 s0 h1 h2 hj => ?_) p (List.mem_cons_of_mem _ hpe)
    by_cases hk : k = s.g.bo
    · subst hk; exact hfr _
    have h1' : (k, l1) ∈ entries first.laz := (List.mem_cons.mp h1).resolve_left fun h => hk (congrArg Prod.fst h)
    have h2' : (k, m1) ∈ entries second := (List.mem_cons.mp h2).resolve_left fun h => hk (congrArg Prod.fst h)
    exact meanSureAt_join T (hent _ (List.mem_cons_self ..) _ h1')
      (hent _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ h2') hj
      fun c hc hkin hh r hr hnd hnq =>
        (List.pairwise_cons.mp (hC k c hc hkin hh r hr hnd hnq)).1 second (List.mem_singleton_self _) _ h1' _ h2' rfl rfl
  · exact hent l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl)) p hpe

/-! ## `+copy` of each rider in turn (`copyAll`) -/

/-- The join of two quiet sure needs is quiet. -/
theorem quiet_join {s1 s2 s : Sure S} (h1 : Quiet s1) (h2 : Quiet s2) (hj : JoinSure (Map := Map) s1 s2 s) : Quiet s := by
  obtain ⟨g0, g1, ops, hc, hl⟩ := hj
  rw [h1.1, copyNeed_none_left] at hc
  simp only [Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨⟨hn, -⟩, -⟩ := hc
  exact ⟨hn ▸ h2.1, by rw [hl]; exact toList_uni_nil h1.2 h2.2⟩

/-- **`CopyOneSide` after a `+copy`**: of the merged tree and the remaining trees (an entry of the merged tree
at a live key is one of the two trees' or a join of one of each, quiet when both are). -/
theorem copyOneSide_copy {Γ : Type} {first : NextL S} {second : Lazy S} {rest R : List (Lazy S)} {γ : Γ}
    {Gs : List (GEl S Γ)} (hn : NoA first.th) {s : GenSf Map} {x : NextL S} {s' : GenSf Map}
    (e : liftS (copyL first second) s = some (x, s')) (D : MI ((first.goal, second :: R, γ) :: Gs) s)
    (hC : CopyOneSide s (first.laz :: second :: rest)) (hU : LabUniq first.laz ∧ LabUniq second) :
    CopyOneSide s' (x.laz :: rest) := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have T := (nc_copyL first second hn).tg s.g x g' D.lab e'
  have e2 := e'
  unfold copyL at e2
  obtain ⟨o, g1, ho, e2⟩ := bind_some e2
  obtain ⟨laz, g2, hc, e2⟩ := bind_some e2
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨rfl, hg⟩ := e2
  rw [hg] at hc
  rw [emit_apply] at ho
  simp only [Option.some.injEq, Prod.mk.injEq] at ho
  obtain ⟨rfl, rfl⟩ := ho
  have J := joins_copyLazyL s.g.bo first.laz second _ _ _ hU.1 hU.2 hc
  intro k c hc' hkin hh r hr hnd hnq
  have P := hC k c hc' hkin hh r hr (fun h => hnd (T.ops r h)) hnq
  have hk : k ≠ s.g.bo := fun h => absurd (D.klt k c hc' hh) (by rw [h]; exact Nat.lt_irrefl _)
  obtain ⟨P1, P2⟩ := List.pairwise_cons.mp P
  obtain ⟨P2, P3⟩ := List.pairwise_cons.mp P2
  refine List.pairwise_cons.mpr ⟨fun b hb l hl m hm hlk hmk => ?_, P3⟩
  have A := P1 b (List.mem_cons_of_mem _ hb)
  have B := P2 b hb
  rcases J l (List.mem_cons_of_mem _ hl) with h | h | ⟨l0, m0, h1, h2, hj⟩
  · have h' : l ∈ entries first.laz :=
      (List.mem_cons.mp h).resolve_left fun h => hk (hlk.symm.trans (congrArg Prod.fst h))
    exact A l h' m hm hlk hmk
  · have h' : l ∈ entries second :=
      (List.mem_cons.mp h).resolve_left fun h => hk (hlk.symm.trans (congrArg Prod.fst h))
    exact B l h' m hm hlk hmk
  · have h1' : (l.1, l0) ∈ entries first.laz :=
      (List.mem_cons.mp h1).resolve_left fun h => hk (hlk.symm.trans (congrArg Prod.fst h))
    have h2' : (l.1, m0) ∈ entries second :=
      (List.mem_cons.mp h2).resolve_left fun h => hk (hlk.symm.trans (congrArg Prod.fst h))
    rcases A _ h1' m hm hlk hmk with q1 | q
    · rcases B _ h2' m hm hlk hmk with q2 | q
      · exact Or.inl (quiet_join q1 q2 hj)
      · exact Or.inr q
    · exact Or.inr q

/-- **A merge of two `LabUniq` trees is `LabUniq`** (`lab_copyL`). -/
theorem labUniq_copyL {first : NextL S} {second : Lazy S} {g g' : Comp.Gen Map} {nex : NextL S}
    (h : copyL first second g = some (nex, g')) (h1 : LabUniq first.laz) (h2 : LabUniq second) : LabUniq nex.laz :=
  (lab_copyL (Q := fun _ => True) h h1 h2 (fun _ _ => trivial) (fun _ _ => trivial)).1

theorem liftS_of_some {α : Type} {m : CM Map α} {s : GenSf Map} {a : α} {g' : Comp.Gen Map} (h : m s.g = some (a, g')) :
    liftS m s = some (a, ⟨g', s.soft⟩) := by
  unfold liftS; rw [h]; rfl

/-- **`hcopyAll` at `MI`** where `CopyOneSide` holds of the goal's tree and the riders it takes (`mi_copy` at
each, `copyOneSide_copy` between). -/
theorem mi_copyAll {Γ : Type} (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) :
    ∀ (bys : List (Lazy S)) (nex : NextL S) (s : GenSf Map) (x : NextL S) (s' : GenSf Map), NoA nex.th →
    liftS (copyAll nex bys) s = some (x, s') → MI ((nex.goal, bys ++ R, γ) :: Gs) s → CopyOneSide s (nex.laz :: bys) →
    (LabUniq nex.laz ∧ ∀ b ∈ bys, LabUniq b) → MI ((x.goal, R, γ) :: Gs) s'
  | [], nex, s, x, s', hn, e, D, _, _ => by
    obtain ⟨g', e', rfl⟩ := liftS_some e
    simp only [copyAll, pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact D
  | b :: rest, nex, s, x, s', hn, e, D, hC, hU => by
    obtain ⟨g', e', rfl⟩ := liftS_some e
    rw [copyAll] at e'
    obtain ⟨nex1, g1, e1, e2⟩ := bind_some e'
    have l1 := liftS_of_some (s := s) e1
    have hC2 : CopyOneSide s [nex.laz, b] := fun k c hc hk hh r hr hnd hnq =>
      List.pairwise_cons.mpr ⟨fun b' hb' => by
        rw [List.mem_singleton] at hb'
        subst hb'
        exact (List.pairwise_cons.mp (hC k c hc hk hh r hr hnd hnq)).1 _ (List.mem_cons_self ..),
        List.pairwise_singleton _ _⟩
    have hU2 : LabUniq nex.laz ∧ LabUniq b := ⟨hU.1, hU.2 b (List.mem_cons_self ..)⟩
    have D1 := mi_copy nex b (rest ++ R) γ Gs hn s nex1 _ l1 D hC2 hU2
    have C1 := copyOneSide_copy (rest := rest) hn l1 D hC hU2
    have hn1 : NoA nex1.th := by
      unfold copyL at e1
      obtain ⟨o, g3, -, e1⟩ := bind_some e1
      obtain ⟨laz, g4, -, e1⟩ := bind_some e1
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, -⟩ := e1
      exact noA_jmp0 o
    exact mi_copyAll R γ Gs rest nex1 ⟨g1, s.soft⟩ x ⟨g', s.soft⟩ hn1 (liftS_of_some e2) D1 C1
      ⟨labUniq_copyL e1 hU2.1 hU2.2, fun b' hb' => hU.2 b' (List.mem_cons_of_mem _ hb')⟩

#check @Quiet
#check @toList_uni_nil
#check @copyNeed_none_left
#check @copyNeed_none_right
#check @meanSureAt_join
#check @CopyOneSide
#check @NotLive
#check @labUniq_copyL
#check @notLive_mean
#check @NotLive.mono
#check @MI.notLive_fresh
#check @mi_copy
#check @quiet_join
#check @copyOneSide_copy
#check @liftS_of_some
#check @mi_copyAll

end Raw
end SkaModel
end Formalization
