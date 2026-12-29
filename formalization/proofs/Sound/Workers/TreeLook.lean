import proofs.Sound.Workers.WorkerLoop
import proofs.Sound.Compile.FinShapeDesc

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler Lazy Worker Drv

theorem tree_path : ∀ (a : Nat) (n : Need) (lop : List Pole) (g g' : Comp.Gen TM) (n' : Need)
    (lop' : List Pole), lookPath n a lop g = some ((n',lop'),g') → Tree (needToOrd n) →
    (NoneAt (needToOrd n) a ∨ CellAt (needToOrd n) a) →
    Tree (needToOrd n') ∧ needToOrd n' = sureLook a (needToOrd n)
  | a,n,lop,g,g',n',lop',h,ht,ha => by
    rw [lookPath.eq_def] at h
    rw [sureLook.eq_def]
    by_cases h1 : a ≤ 1
    · simp only [h1,dite_true] at h ⊢
      cases n with
      | none =>
        obtain ⟨r,g₁,_,h⟩ := bindC_some h
        change some ((Need.this r,lop),g₁) = _ at h
        cases h; exact ⟨.leaf,rfl⟩
      | this => exact (ha.elim id id).elim
      | both | lax => cases ht
      | pair p q =>
        change some ((Need.pair p q,lop),g) = _ at h
        cases h; exact ⟨ht,rfl⟩
    simp only [h1,dite_false] at h ⊢
    have he : ∀ u v, needToOrd (consNeed u v) = consOrd (needToOrd u) (needToOrd v) := by
      intro u v; cases u <;> cases v <;> rfl
    have hstep : ∀ p q, (n = .pair p q ∨ n = .none ∧ p = .none ∧ q = .none) →
        Tree (needToOrd p) ∧ Tree (needToOrd q) ∧
        (if cap a = 2 then NoneAt (needToOrd p) (mas a) ∨ CellAt (needToOrd p) (mas a)
         else NoneAt (needToOrd q) (mas a) ∨ CellAt (needToOrd q) (mas a)) := by
      rintro p q (rfl|⟨rfl,rfl,rfl⟩)
      · cases ht with
        | pair hp hq =>
          refine ⟨hp,hq,?_⟩
          simp only [needToOrd,NoneAt,CellAt,h1,ite_false] at ha
          split <;> rename_i hcap <;> simp only [hcap,ite_true,ite_false] at ha <;>
            exact ha.imp And.right id
      · exact ⟨.empty,.empty,by split <;> exact .inl trivial⟩
    cases n with
    | this => exact (ha.elim id id).elim
    | both | lax => cases ht
    | none | pair =>
      all_goals
        first | obtain ⟨hp,hq,hm⟩ := hstep _ _ (.inl rfl)
              | obtain ⟨hp,hq,hm⟩ := hstep _ _ (.inr ⟨rfl,rfl,rfl⟩)
        simp only [split3,needToOrd,ordHalves,ordRebuild] at h ⊢
        by_cases hc : cap a = 2
        · simp only [hc,ite_true] at hm h ⊢
          obtain ⟨⟨x,l⟩,g₁,hx,h⟩ := bindC_some h
          obtain ⟨tx,ex⟩ := tree_path (mas a) _ _ _ _ _ _ hx hp hm
          obtain ⟨e,rfl⟩ := pureC_some h
          cases e
          rw [wrapN,he]
          exact ⟨tx.cons hq,by rw [ex] <;> rfl⟩
        · simp only [hc,ite_false] at hm h ⊢
          obtain ⟨⟨x,l⟩,g₁,hx,h⟩ := bindC_some h
          obtain ⟨tx,ex⟩ := tree_path (mas a) _ _ _ _ _ _ hx hq hm
          obtain ⟨e,rfl⟩ := pureC_some h
          cases e
          rw [wrapN,he]
          exact ⟨hp.cons tx,by rw [ex] <;> rfl⟩
termination_by a => a
decreasing_by all_goals exact mas_lt a (by omega)

theorem tree_fold : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Comp.Gen TM) (n' : Need)
    (lop' : List Pole), lookFold l (n,lop) g = some ((n',lop'),g') → Tree (needToOrd n) →
    Desc l → (∀ a ∈ l, 2 ≤ a → NoneAt (needToOrd n) a ∨ CellAt (needToOrd n) a) →
    Tree (needToOrd n')
  | [],n,lop,g,g',n',lop',h,ht,_,_ => by
    change some ((n,lop),g) = _ at h
    cases h; exact ht
  | a::l,n,lop,g,g',n',lop',h,ht,hd,hX => by
    obtain ⟨⟨m,w⟩,g₁,h₁,h₂⟩ := bindC_some h
    have D := List.pairwise_cons.mp hd
    unfold RunSpec.lookStep at h₁
    split at h₁
    · obtain ⟨e,rfl⟩ := pureC_some h₁
      cases e
      exact tree_fold l _ _ _ _ _ _ h₂ ht D.2 (fun b hb => hX _ (.tail _ hb))
    split at h₁
    · cases h₁
    have ha : 2 ≤ a := by omega
    have hy := hX a (.head _) ha
    obtain ⟨t,e⟩ := tree_path _ _ _ _ _ _ _ h₁ ht hy
    refine tree_fold l _ _ _ _ _ _ h₂ t D.2 ?_
    intro b hb hb2
    have hbX := hX b (.tail _ hb) hb2
    have hba : b < a := D.1 b hb
    rw [e]
    rcases hy with hN|hC
    · rw [sureLook_free _ _ hN]
      rcases off_or_above a b (by omega) (by omega) (by omega) with hO|hA|hA
      · rcases hbX with h|h
        · exact .inl (noneAt_uni _ _ b hO h)
        · exact .inr (cellAt_uni_path _ a b hN (.inl h))
      · exact .inr (cellAt_uni_path _ a b hN (.inr hA))
      · have := above_lt _ _ hA; omega
    · rw [sureLook_cell _ _ hC]; exact hbX


theorem SoftTree.target {sur : Sure LS} (hs : SoftTree sur) {less : Cape} {ned opn tgt : Need}
    {lok : LS} {pre lop : List Pole} {g g' : Comp.Gen TM}
    (hl : coerceLok sur.lok less ned = some lok)
    (ho : laxOpen ned sur.ned (looks lok) = (opn,pre))
    (hsr : sureRequireLook ⟨opn,lok⟩ g = some ((tgt,lop),g')) :
    Tree (needToOrd tgt) := by
  rw [sureRequireLook_eq] at hsr
  rcases hs.2 with h|h
  · rw [h] at ho
    have same : ∀ l, laxOpen ned .none l = (.none,[]) := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        unfold laxOpen at *
        rw [List.foldl_cons]
        cases ned <;> exact ih
    rw [same] at ho
    cases ho
    exact tree_fold (looks lok) .none _ _ _ _ _ hsr .empty (looks_desc lok) (fun _ _ _ => .inl trivial)
  · have hn : looks lok = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      have hm := (lokFold_mem less ned (looks sur.lok) HoonSet.empty lok
        (by rw [← coerceLok_eq]; exact hl)).1 a ((mem_looks a lok).1 ha)
      rcases hm with hm|hm
      · rw [toList_empty] at hm; cases hm
      · rw [looks_eq_nil.mpr h] at hm; cases hm
    rw [hn] at ho
    change (sur.ned,[]) = (opn,pre) at ho
    cases ho
    exact tree_fold (looks lok) _ _ _ _ _ _ hsr hs.1 (looks_desc lok) (by simp [hn])

end Formalization.SkaModel.RunSpec
