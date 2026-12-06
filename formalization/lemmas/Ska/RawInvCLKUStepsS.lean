import lemmas.Ska.RawInvCLKURunCases

/-!
# The fields of `KUStepsS` (track O22)

README Gaps 14.  The step facts `kurs_run` (`RawInvCLKURunCases.lean`) rests on beyond `KUSteps`,
proved from the Hoon's text as the model has it (O21's questions, answered by the author's reading):

* `+fork-sure` (`kus_forkSure`): both halves' registers are fresh from `re` (`+fork-need` takes
  `r-0`, `r-1` from `re` at each `%this` and `%both`), so the count holds from no register at all.
* `+sect` (`kur_sect`): its tree is the two branch results' trees under one fork at two fresh
  labels; its threading (`+sect`'s `rep`s) only takes join parameters from `re` and keeps `bo`.
* `+past` of a fork (`pastFork_count_ll`): each fork entry's kid goes under one bond at the same
  label; no register is added.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## `+fork-sure` -/

theorem rb_emir (o : Nat) (b : Blob) : RB (Map := Map) (emir o b) := fun g x g' e => by
  unfold emir at e
  cases e
  split <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- **The loop of `+fork-need`**: every register of both halves is fresh. -/
theorem kus_forkNeedGo : ∀ (ned : Need),
    KUC (Map := Map) [] (forkNeedGo ned) (fun x => flattenNeed x.1 ++ flattenNeed x.2)
  | Need.none => by unfold forkNeedGo; exact ku_pure fun y => by simp [flattenNeed]
  | Need.this _ => by
    unfold forkNeedGo
    exact ku_bind (ku_re []) fun r0 => ku_bind (ku_re _) fun r1 => ku_pure fun y => by
      simp [flattenNeed]
  | Need.pair p q => by
    unfold forkNeedGo
    refine ku_bind (kus_forkNeedGo p) fun x => ?_
    rcases x with ⟨h0, h1⟩
    refine ku_bind (ku_mono (kus_frame (flattenNeed h0 ++ flattenNeed h1) (kus_forkNeedGo q)) (fun y => by simp)
      (fun _ _ => Nat.le_refl _)) fun x => ?_
    rcases x with ⟨t0, t1⟩
    exact ku_pure fun y => by simp only [flattenNeed, List.count_append]; omega
  | Need.both _ h t => by
    unfold forkNeedGo
    refine ku_bind (ku_re []) fun r0 => ku_bind (ku_re _) fun r1 => ?_
    refine ku_bind (kus_frame ([] ++ [r0] ++ [r1]) (kus_forkNeedGo h)) fun x => ?_
    rcases x with ⟨h0, h1⟩
    refine ku_bind (ku_mono (kus_frame (flattenNeed h0 ++ flattenNeed h1 ++ ([] ++ [r0] ++ [r1]))
      (kus_forkNeedGo t)) (fun y => by simp) (fun _ _ => Nat.le_refl _)) fun x => ?_
    rcases x with ⟨t0, t1⟩
    exact ku_pure fun y => by simp only [flattenNeed, List.count_append, List.count_cons]; omega

/-- **`+fork-sure`** (the field `forkSure` of `KUStepsS`). -/
theorem kus_forkSure (sur : Sure S) (o o0 o1 : Nat) :
    KUC (Map := Map) (flattenNeed sur.ned) (forkSure sur o o0 o1)
      (fun x => flattenNeed x.1.ned ++ flattenNeed x.2.ned) := by
  unfold forkSure forkNeed
  refine ku_bind (r1 := fun x : Need × Need => flattenNeed x.1 ++ flattenNeed x.2)
    (ku_bind (ku_mono (kus_forkNeedGo sur.ned) (fun y => kur_cnt0 _ y) (fun _ _ => Nat.le_refl _))
    fun x => ?_) fun x => ?_
  · rcases x with ⟨n0, n1⟩
    refine ku_bind (ku_ofRB (rb_emit _) _) fun barg => ku_bind (ku_ofRB (rb_emir _ _) _) fun _ =>
      ku_bind (ku_ofRB (rb_emir _ _) _) fun _ => ku_pure (ro := fun x : Need × Need => flattenNeed x.1 ++ flattenNeed x.2)
        fun y => Nat.le_refl _
  · rcases x with ⟨n0, n1⟩
    exact ku_pure fun y => Nat.le_refl _

/-! ## `+sect` -/

theorem rb_sectStep (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) (acc : SectAcc Map) (k : Nat) :
    RB (Map := Map) (sectStep rid yes made acc k) := fun g x g' e => by
  unfold sectStep at e
  dsimp only at e
  split at e
  · cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · split at e
    · cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · split at e
      · cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · cases e; exact ⟨Nat.le_succ _, Nat.le_refl _⟩

theorem rb_foldlM_sectStep (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) :
    ∀ (ks : List Nat) (acc : SectAcc Map), RB (Map := Map) (ks.foldlM (sectStep rid yes made) acc)
  | [], acc => by simp only [List.foldlM]; exact rb_pure _
  | k :: ks, acc => by
    simp only [List.foldlM]
    exact rb_bind (rb_sectStep rid yes made acc k) fun a => rb_foldlM_sectStep rid yes made ks a

theorem rb_jabBlock (o : Nat) (f : Blob → Option Blob) : RB (Map := Map) (jabBlock o f) := fun g x g' e => by
  unfold jabBlock at e
  obtain ⟨b, -, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b', -, e⟩ := Option.map_eq_some_iff.mp e
  cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- **The threading of `+sect`**: its join parameters come from `re`, `bo` is kept. -/
theorem rb_sectThread (rid o0end o1end : Nat) (cB cW : Map (Nat × List Nat)) :
    RB (Map := Map) (sectThread rid o0end o1end cB cW) := fun g x g' e => by
  unfold sectThread at e
  obtain ⟨b0, -, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b1, -, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  rotate_left
  · cases e
  split at e
  · cases e
  obtain ⟨bt, -, e⟩ := Option.bind_eq_some_iff.mp e
  exact (rb_bind (rb_foldlM_sectStep _ _ _ _ _) fun acc => rb_bind (rb_foldlM_sectStep _ _ _ _ _) fun acc =>
    rb_bind (rb_jabBlock _ _) fun _ => rb_bind (rb_jabBlock _ _) fun _ => rb_jabBlock _ _) _ _ _ e

/-- **`+sect`** (the field `sect` of `KUStepsS`): the two branch results' trees under one fork at the
two fresh blocks where the branches begin. -/
theorem kur_sect (nex0 nex1 : NextL S) (o0 o1 : Nat) (rb : List Nat) (cb cw : Map (Nat × List Nat)) :
    kurT (Map := Map) id (fun g => LL nex0.laz g ∧ LL nex1.laz g) (sarR nex0.laz ++ sarR nex1.laz)
      (sect nex0 nex1 o0 o1 rb cb cw) (fun x g => LL x.1 g) (fun x => sarR x.1) := by
  unfold sect
  split
  · exact kur_fail
  · have F01 : BoMono (Map := Map) id fun g => LL nex0.laz g ∧ LL nex1.laz g :=
      fun g g' k h => ⟨boMono_ll _ g g' k h.1, boMono_ll _ g g' k h.2⟩
    refine kur_bind (kur_emitF kuLift_id F01 _ _) fun o0b => ?_
    refine kur_bind (kur_emitF kuLift_id (F := fun g => o0b < g.bo ∧ (LL nex0.laz g ∧ LL nex1.laz g))
      (fun g g' k h => ⟨Nat.lt_of_lt_of_le h.1 k, F01 g g' k h.2⟩) _ _) fun o1b => ?_
    have F3 : BoMono (Map := Map) id fun g => o1b < g.bo ∧ (o0b < g.bo ∧ (LL nex0.laz g ∧ LL nex1.laz g)) :=
      fun g g' k h => ⟨Nat.lt_of_lt_of_le h.1 k, Nat.lt_of_lt_of_le h.2.1 k, F01 g g' k h.2.2⟩
    refine kur_bind (kurs_rbF F3 (rbs_liftS kuLift_id (rb_setTag _ _)) _) fun _ => ?_
    refine kur_bind (kurs_rbF F3 (rbs_liftS kuLift_id (rb_setTag _ _)) _) fun _ => ?_
    refine kur_bind (kurs_rbF F3 (rbs_liftS kuLift_id rb_get) _) fun g => ?_
    dsimp only
    refine kur_ite _ ?_ (kur_bind (kurs_rbF F3 (rbs_liftS kuLift_id (rb_sectThread _ _ _ _ _)) _) fun _ => ?_)
    all_goals
      refine kur_ite _ kur_fail (kur_ite _ kur_fail ?_)
      refine kur_pure (fun g h => ll_fork1 h.2.1 h.1 h.2.2.1 h.2.2.2) fun y => ?_
      show (sarR (mk Sure.bunt [((o0b, nex0.laz), (o1b, nex1.laz))] [])).count y ≤ _
      rw [sarR_fork1]; exact Nat.le_refl _

/-! ## `+past` of a fork -/

/-- The fork entries of `+past-fork`'s tree: each kid under one bond at its own label. -/
def pastWrap (e : ForkE S) : ForkE S :=
  ((e.1.1, mk Sure.bunt [] [(e.1.1, e.1.2)]), (e.2.1, mk Sure.bunt [] [(e.2.1, e.2.2)]))

theorem regsL_pastWrap : ∀ f : List (ForkE S), regsL (forkEntries (f.map pastWrap)) = regsL (forkEntries f)
  | [] => rfl
  | ((oy, y), (on, n)) :: rest => by
    simp only [List.map_cons, pastWrap]
    rw [regsL_fork_cons, regsL_fork_cons, regsL_pastWrap rest, sarR_bond1, sarR_bond1]

theorem mem_pastWrap : ∀ (f : List (ForkE S)) (e : Nat × Lazy S), e ∈ forkEntries (f.map pastWrap) →
    e ∈ forkEntries f ∨ ∃ l, e = (e.1, mk Sure.bunt [] [(e.1, l)]) ∧ (e.1, l) ∈ forkEntries f
  | [], e, h => by simp [forkEntries] at h
  | ((oy, y), (on, n)) :: rest, e, h => by
    have hm : ∀ x, x ∈ forkEntries (((oy, y), (on, n)) :: rest) ↔
        x = (oy, y) ∨ (x ∈ entries y ∨ x = (on, n) ∨ x ∈ entries n) ∨ x ∈ forkEntries rest := fun x => by
      simp only [forkEntries, List.cons_append, List.mem_cons, List.mem_append]
    simp only [List.map_cons, pastWrap, forkEntries, entries, bondEntries, List.append_nil, List.cons_append,
      List.mem_cons, List.mem_append] at h
    rcases h with rfl | rfl | (h | rfl | rfl | h) | h
    · exact Or.inr ⟨y, rfl, (hm _).2 (Or.inl rfl)⟩
    · exact Or.inl ((hm _).2 (Or.inl rfl))
    · exact Or.inl ((hm _).2 (Or.inr (Or.inl (Or.inl h))))
    · exact Or.inr ⟨n, rfl, (hm _).2 (Or.inr (Or.inl (Or.inr (Or.inl rfl))))⟩
    · exact Or.inl ((hm _).2 (Or.inr (Or.inl (Or.inr (Or.inl rfl)))))
    · exact Or.inl ((hm _).2 (Or.inr (Or.inl (Or.inr (Or.inr h)))))
    · rcases mem_pastWrap rest e h with h | ⟨l, he, hl⟩
      · exact Or.inl ((hm _).2 (Or.inr (Or.inr h)))
      · exact Or.inr ⟨l, he, (hm _).2 (Or.inr (Or.inr hl))⟩

/-- **`+past` of a fork** (the field `pastFork` of `KUStepsS`): no register is added, `LL` is kept. -/
theorem pastFork_count_ll (cod : Bell → Option Bool) (laz l : Lazy S) (nom : Nomm)
    (h : pastFork cod laz nom = some l) :
    (∀ y, (sarR l).count y ≤ (sarR laz).count y) ∧ ∀ g : Comp.Gen Map, LL laz g → LL l g := by
  unfold pastFork at h
  split at h
  · cases h
  · cases h; exact ⟨fun _ => Nat.le_refl _, fun _ h => h⟩
  · cases h
    rcases laz with ⟨s, f, b⟩
    have hf : (f.map fun e => ((e.1.1, mk Sure.bunt [] [(e.1.1, e.1.2)]), (e.2.1, mk Sure.bunt [] [(e.2.1, e.2.2)])))
        = f.map pastWrap := rfl
    simp only [sure_mk, fork_mk, bond_mk, hf]
    have hent : ∀ e ∈ entries (mk s (f.map pastWrap) b), e ∈ entries (mk s f b) ∨
        ∃ l, e = (e.1, mk Sure.bunt [] [(e.1, l)]) ∧ (e.1, l) ∈ entries (mk s f b) := by
      intro e he
      simp only [entries, List.mem_append] at he ⊢
      rcases he with he | he
      · exact Or.inl (Or.inl he)
      · rcases mem_pastWrap f e he with he | ⟨l, h1, h2⟩
        · exact Or.inl (Or.inr he)
        · exact Or.inr ⟨l, h1, Or.inr h2⟩
    refine ⟨fun y => ?_, fun g hl => ⟨fun e he => ?_, fun e he => ?_⟩⟩
    · rw [sarR_mk, sarR_mk, regsL_pastWrap]; exact Nat.le_refl _
    · rcases List.mem_cons.mp he with rfl | he
      · have := hl.1 _ (List.mem_cons_self ..)
        simp only [fork_mk, bond_mk, List.map_map] at this ⊢
        exact this
      · rcases hent e he with he | ⟨l, h1, h2⟩
        · exact hl.1 e (List.mem_cons_of_mem _ he)
        · rw [h1]; simp
    · rcases hent e he with he | ⟨l, h1, h2⟩
      · exact hl.2 e he
      · exact hl.2 (e.1, l) h2

#check @rb_emir
#check @kus_forkNeedGo
#check @kus_forkSure
#check @rb_sectStep
#check @rb_foldlM_sectStep
#check @rb_jabBlock
#check @rb_sectThread
#check @kur_sect
#check @pastWrap
#check @regsL_pastWrap
#check @mem_pastWrap
#check @pastFork_count_ll

end Raw
end SkaModel
end Formalization
