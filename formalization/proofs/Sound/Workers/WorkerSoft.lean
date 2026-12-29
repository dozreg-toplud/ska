import proofs.Sound.Workers.WorkerLoopC
import proofs.Sound.Workers.EntryWalk

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy Worker

variable {libS : Lib} [LibAt libS]
set_option maxHeartbeats 1600000

theorem workerGate_soft (cal : List Nat) (sur0 : NeedOrd) (kk : Sock) {nedF : Need} {less : Cape} {d subj : Noun}
    {P : Regs → Prop} {o : Nat} {su : Sure LS} {s s' : GenSf TM} {sp : SoftPart} {c : SoftCall}
    (H : Complete (needToOrd nedF)) (HT : SoftTree su)
    (h : workerSureS nedF o su less s = some ((), s'))
    (hd : s.g.drop = false) (hp : HoonMap.get s.sofp o = some sp) (hc : HoonMap.get s.soft sp.o = some c)
    (hcn : capeNorm less = true) (hfc : FitsCape less d subj) (hfit : fits nedF subj = true)
    (hH : ∀ m, P m → Holds nedF subj m)
    (hnl : noLax su.ned = true) (hnd : (flattenNeed su.ned).Nodup) (hlt : ∀ x ∈ flattenNeed su.ned, x < s.g.re)
    (hcal : ∀ r ∈ cal, r < s.g.re)
    (hnF : ∀ x ∈ flattenNeed nedF, x < s.g.re ∧ x ∉ flattenNeed su.ned)
    (hPw : ∀ m x w, P m → x ∉ flattenNeed nedF → P (HoonMap.put m x (some w))) :
    ∃ K KB R, GateC cal sur0 kk P (· ∈ flattenNeed nedF)
      ⟨subj, su.ned, HoonSet.toList su.lok, sp.node, sp.pre⟩ sp c s s' K KB R
      (fun x => x ∈ flattenNeed su.ned ∨ (s.g.re ≤ x ∧ x < s'.g.re)) := by
  obtain ⟨lok, opn, pre, tgt, lop, g1, s2, hsane, hlok, hop, hsrl, hsoftc, hadd, hloop⟩ := workerSureS_parts h
  simp only [hp] at hadd hloop
  have hl := hsoftc (by rw [hp]; rfl)
  obtain ⟨hpre0, hlop0⟩ := List.append_eq_nil_iff.1 hl
  subst hpre0
  subst hlop0
  rw [List.nil_append] at hadd
  have hsb : (flattenNeed opn).Sublist (flattenNeed su.ned) := by
    have := laxOpen_sub nedF su.ned (looks lok)
    rw [hop] at this; exact this
  have hnlo : noLax opn = true := by
    have := (laxOpen_noLax nedF su.ned (looks lok) hnl).1
    rw [hop] at this; exact this
  obtain ⟨hg, hre, hndT, hregT, _⟩ :=
    sureRequireLook_sem ⟨opn, lok⟩ s.g g1 tgt [] hsrl (hnd.sublist hsb) (fun x hx => hlt x (hsb.subset hx))
  have hnlT := (sureRequireLook_noLax hsrl hnlo).1
  have hlk := softSane_look hp (hsane sp hp)
  have hkeep : ∀ a ∈ looks lok, LookOK sp.node sp.pre a := fun a ha => by
    have hm := (lokFold_mem less nedF (looks su.lok) HoonSet.empty lok
      (by rw [← coerceLok_eq]; exact hlok)).1 a ((mem_looks a lok).1 ha)
    rcases hm with hm | hm
    · rw [toList_empty] at hm; cases hm
    · exact softLook_ok hlk a ((mem_looks a su.lok).1 hm)
  -- the cut of the request of the entry is the cut against the need that the loop is given
  have hlooks := coerceLok_looks hlok d subj hcn hfc hfit
  have hcut3 := (lookFold_cut cal sur0 kk (looks lok) opn [] s.g g1 tgt
    (by rw [← sureRequireLook_eq (⟨opn, lok⟩ : Sure LS)]; exact hsrl) hcal subj sp.node sp.pre hkeep).1
  rw [all_looks] at hcut3
  have hcutA : CutR cal (cutOne sur0 kk ⟨subj, su.ned, HoonSet.toList su.lok, sp.node, sp.pre⟩)
      (softCut sur0 kk tgt subj sp.node sp.pre) := by
    show CutR cal (if (HoonSet.toList su.lok).all (fun a => (slot? a subj).isSome) then
      softCut sur0 kk su.ned subj sp.node sp.pre else Option.none) _
    rw [hlooks]
    by_cases hall : (HoonSet.toList lok).all (fun a => (slot? a subj).isSome) = true
    · rw [ite_eq_left hall] at hcut3 ⊢
      have e := laxOpen_cut sur0 kk nedF su.ned (looks lok) subj sp.node sp.pre hnl (fun a ha =>
        List.all_eq_true.1 hall a ((mem_looks a lok).1 ha))
      rw [hop] at e
      rw [← e]; exact hcut3
    · rw [ite_eq_right hall] at hcut3 ⊢; exact hcut3
  -- no op in front of the block of the bond
  obtain ⟨g4, h4', rfl⟩ := liftS_some hadd
  have hd1 : g1.drop = false := by rw [hg]; exact hd
  have hp4 := prep_addOps _ _ _ _ hd1 h4'
  have hd4 : g4.drop = false := by have := congrArg Comp.Gen.drop hp4.rest; rw [this]; exact hd1
  have hre4 : g4.re = g1.re := addOps_re h4'
  -- the place at the axis 1
  obtain ⟨np, hnp, hcutnp⟩ : ∃ np : Nat × Nat,
      (softRel sp.node sp.pre 1 = some np ∨ (sp.node ≠ 0 ∧ sp.pre = 0)) ∧
      softCut sur0 kk tgt subj np.1 np.2 = softCut sur0 kk tgt subj sp.node sp.pre := by
    by_cases hn : sp.node = 0
    · refine ⟨(0, 1), Or.inl (by unfold softRel; rw [ite_eq_left hn]), ?_⟩
      rw [hn, softCut_zero sur0 kk tgt subj sp.pre]
    · by_cases h0 : sp.pre = 0
      · exact ⟨(sp.node, sp.pre), Or.inr ⟨hn, h0⟩, rfl⟩
      · refine ⟨(sp.node, sp.pre), Or.inl ?_, rfl⟩
        unfold softRel; rw [ite_eq_right hn, gep_one (by omega)]; rfl
  have hnotF : ∀ x ∈ flattenNeed tgt, x ∉ flattenNeed nedF := fun x hx hF => by
    rcases hregT x hx with h' | h'
    · exact (hnF x hF).2 (hsb.subset h')
    · have := (hnF x hF).1; omega
  have hltT : ∀ i ∈ flattenNeed tgt, i < g4.re ∧ i ∉ flattenNeed nedF := by
    intro i hi
    refine ⟨?_,hnotF i hi⟩
    rw [hre4]
    exact (hregT i hi).elim (fun h => Nat.lt_of_lt_of_le (hlt i (hsb.subset h)) hre) And.right
  obtain ⟨K, KB, R, L⟩ := workerLoop_soft cal sur0 kk (P := P) (Src := (· ∈ flattenNeed nedF)) hPw nedF 1
    tgt subj np.1 np.2 ⟨g4, s.soft, s.sofp⟩ s' c hloop hd4 hp hc (Nat.le_refl _) hnp H
    (HT.target hlok hop hsrl) hnlT hndT hltT
    (fun i hi => Nat.lt_of_lt_of_le (hcal i hi) (hre4.symm ▸ hre : s.g.re ≤ g4.re))
    (fun i hi => Nat.lt_of_lt_of_le (hnF i hi).1 (hre4.symm ▸ hre : s.g.re ≤ g4.re))
    hfit hH (fun r hr => hr)
  have hD : ∀ x, WD tgt ⟨g4,s.soft,s.sofp⟩ s' x → WD su.ned s s' x := by
    intro x hx
    have e : g4.re ≤ s'.g.re := L.prep.re_le
    rcases hx with hx|hx
    · rcases hregT x hx with h'|h'
      · exact Or.inl (hsb.subset h')
      · exact Or.inr ⟨h'.1,by omega⟩
    · change g4.re ≤ x ∧ _ at hx
      exact Or.inr ⟨by omega,hx.2⟩
  refine ⟨K, KB, R, ?_, L.sofp, L.soft, fun q hq => hD _ (L.kb q hq),
    fun p' hp' r hr => (L.kreg p' hp' r hr).imp (hD r) id,
    L.ksem, fun z hz => ⟨(L.recs z hz).1, fun r hr => hD _ (.inl ((L.recs z hz).2 r hr))⟩, fun u m hu hm => ?_⟩
  · have p1 : Prep (fun _ => []) s.g g1 := by rw [hg]; exact Prep.re s.g _ hre
    exact ((p1.trans hp4).trans L.prep).congr (fun y => by by_cases h1 : y = sp.o <;> simp [h1])
  · obtain ⟨AR, e, r, cr⟩ := L.cut u m hu hm
    refine ⟨AR, e, fun t ht x hx => hD _ (.inl (r t ht x hx)), ?_⟩
    rw [hcutnp] at cr
    exact CutRel.of_cutR hcutA cr

end Formalization.SkaModel.RunSpec
