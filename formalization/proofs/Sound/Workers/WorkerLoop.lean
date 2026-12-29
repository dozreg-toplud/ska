import proofs.Sound.Workers.RebuildOps

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy Worker


theorem worker_free {o : Nat} {P : Nat → Nat → Prop} : ∀ (nd : Need) (x : Nat)
    (tgt : Need) (s s' : GenSf TM), Complete (needToOrd nd) →
    workerLoopS o o none x nd tgt s = some ((), s') → WI need s P → AtBlock s o →
    (∀ r ∈ flattenNeed nd, FreeAll s P r) →
    (∀ d ∈ flattenNeed tgt, FreeAt s P o d) → (WI need s' P ∧ WExt s P s' P) ∧ Fr o s s' := by
  intro nd
  induction nd with
  | none | both | lax => intro x tgt s s' hc; cases hc
  | this r =>
    intro x tgt s s' _ h hw hb hs ht
    simp only [workerLoopS] at h
    refine ⟨?_,fr_loop o _ _ _ _ _ _ h hw.pre.ok.nodrop⟩
    rw [← sureLoopT_none] at h
    exact loop_free _ _ _ _ _ _ h hw hb hs (by simp) ht
  | pair pp q ih jh =>
    intro x tgt s s' hc h hW hB hned htgt
    cases hc with
    | pair ha hb =>
    cases tgt with
    | none =>
      simp only [workerLoopS] at h
      obtain ⟨_, rfl⟩ := pureS_some h
      exact ⟨⟨hW,.refl _ P⟩,.refl _ _⟩
    | this | both =>
      simp only [workerLoopS] at h
      obtain ⟨W,E,F⟩ := rebuild_free hW hB hned htgt h
      exact ⟨⟨W,E⟩,F⟩
    | pair tp tq =>
      simp only [workerLoopS] at h
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      obtain ⟨A,FA⟩ := ih _ tp s s1 ha h1 hW hB
        (fun r hr => hned r (by simp [flattenNeed, hr]))
        (fun r hr => htgt r (by simp [flattenNeed, hr]))
      obtain ⟨B,FB⟩ := jh _ tq s1 s' hb h2 A.1 (hB.ext A.2)
        (fun r hr => A.2.all r (hned r (by simp [flattenNeed, hr])))
        (fun r hr => A.2.loc o r (htgt r (by simp [flattenNeed, hr])))
      exact ⟨⟨B.1, A.2.trans B.2⟩,FA.trans FB⟩
    | lax g r th tt =>
      simp only [workerLoopS] at h
      obtain ⟨u0, s0, h0, h⟩ := bindS_some h
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      have F := ops_free h0 hW hB (fun p hp y hy => by
        simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy; exact htgt _ (by simp [flattenNeed])
        · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy; exact htgt _ (by simp [flattenNeed]))
      obtain ⟨A,FA⟩ := ih _ th s0 s1 ha h1 F.1 (hB.ext F.2)
        (fun y hy => F.2.all y (hned y (by simp [flattenNeed, hy])))
        (fun y hy => F.2.loc o y (htgt y (by simp [flattenNeed, hy])))
      obtain ⟨B,FB⟩ := jh _ tt s1 s' hb h2 A.1 ((hB.ext F.2).ext A.2)
        (fun y hy => A.2.all y (F.2.all y (hned y (by simp [flattenNeed, hy]))))
        (fun y hy => A.2.loc o y (F.2.loc o y (htgt y (by simp [flattenNeed, hy]))))
      exact ⟨⟨B.1, (F.2.trans A.2).trans B.2⟩,(fr_add hW.pre.ok.nodrop h0).trans (FA.trans FB)⟩

theorem worker_bond {l : Nat} {p : SoftPart} {cn : Need} : ∀ (nd : Need) (x : Nat)
    (tgt : Need) (s s' : GenSf TM) (P : Nat → Nat → Prop),
    Complete (needToOrd nd) → Tree (needToOrd tgt) →
    workerLoopS l p.o (some p) x nd tgt s = some ((), s') → WI need s P → RI s P →
    HoonMap.get s.sofp l = some p →
    (∀ r ∈ flattenNeed nd, FreeAll s P r) →
    (∀ r ∈ flattenNeed tgt, P p.o r) → (flattenNeed tgt).Nodup → noLax tgt = true →
    1 ≤ x → NedAt s p.o cn → SubSh cn p x tgt → HN s p x →
    (WI need s' (cut P p.o (flattenNeed tgt)) ∧ WExt s P s' (cut P p.o (flattenNeed tgt))) ∧
      RI s' (cut P p.o (flattenNeed tgt)) ∧ CExt s s' (fun o2 n => o2 = p.o ∧ PlU p x n) := by
  intro nd
  induction nd with
  | none | both | lax => intro x tgt s s' P hc; cases hc
  | this r =>
    intro x tgt s s' P _ _ h hw hr hp hs ht hd hn hx hcn hS hH
    simp only [workerLoopS] at h
    exact (loop_T _ _ _ _ _ _ _ h hw hr hp hs (by simp) ht hd hn hx (.inl rfl) hcn hS hH).2
  | pair pp q ih jh =>
    intro x tgt s s' P hc ht h hW hR hp hned hP hnd hnl hx hcn hS hH
    cases tgt with
    | both | lax => cases ht
    | none =>
      simp only [workerLoopS] at h
      obtain ⟨_, rfl⟩ := pureS_some h
      exact same_T _ hW hR
    | this d =>
      simp only [workerLoopS] at h
      have hsome := hW.pre.ok.sofp l p hp
      cases he : HoonMap.get s.soft p.o with
      | none => rw [he] at hsome; cases hsome
      | some e =>
        obtain ⟨W,E,R,F⟩ := rebuild_bond hc hW hR he hned (hP d (by simp [flattenNeed])) h
        exact ⟨⟨W,E⟩,R,CExt.ofSoft _ F⟩
    | pair tp tq =>
      cases ht with
      | pair ht hu =>
      cases hc with
      | pair ha hb =>
      simp only [workerLoopS] at h
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      have e2 : xDown (some p) x 2 = 2 * x := pegF_2 x
      have e3 : xDown (some p) x 3 = 2 * x + 1 := pegF_3 x
      have hnd' : (flattenNeed tp ++ flattenNeed tq).Nodup := hnd
      have hnl' : noLax tp = true ∧ noLax tq = true := by simpa [noLax] using hnl
      have hSS := SubSh.halves hx hS (Or.inl rfl)
      obtain ⟨A, R1, X1⟩ := ih _ tp s s1 P ha ht h1 hW hR hp
        (fun r hr => hned r (by simp [flattenNeed, hr]))
        (fun r hr => hP r (by simp [flattenNeed, hr])) ((List.nodup_append.1 hnd').1) hnl'.1
        (by rw [e2]; omega) hcn
        (by rw [e2]; exact hSS.1) (by rw [e2]; exact hH.sub (underP_two x))
      have hp1 : HoonMap.get s1.sofp l = some p := by rw [A.2.sofp]; exact hp
      have X1' : CExt s s1 (fun o2 n => o2 = p.o ∧ PlU p (2 * x) n) := by rw [← e2]; exact X1
      obtain ⟨B, R2, X2⟩ := jh _ tq s1 s' _ hb hu h2 A.1 R1 hp1
        (fun r hr => A.2.all r (hned r (by simp [flattenNeed, hr])))
        (pend_cut (fun r hr => hP r (by simp [flattenNeed, hr]))
          (fun r hr hA => (List.nodup_append.1 hnd').2.2 r hA r hr rfl))
        ((List.nodup_append.1 hnd').2.1) hnl'.2
        (by rw [e3]; omega) (hcn.ext X1)
        (by rw [e3]; exact hSS.2) (by rw [e3]; exact hH.sib hx X1')
      have X2' : CExt s1 s' (fun o2 n => o2 = p.o ∧ PlU p (2 * x + 1) n) := by rw [← e3]; exact X2
      exact ⟨seq_soft A B, R2.shrink cut_app,
        (X1'.mono (fun o n hn => ⟨hn.1, hn.2.sub (underP_two x)⟩)).trans
          (X2'.mono (fun o n hn => ⟨hn.1, hn.2.sub (underP_three x)⟩))⟩

end Formalization.SkaModel.RunSpec
