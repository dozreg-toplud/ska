import proofs.Sound.Workers.EntryNorm
import proofs.Total.CoerceMid
import proofs.Total.PesWalk

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs)
open Lazy Worker

theorem KonOK.rdp {S : Nat → Prop} {l : List Pole} (h : KonOK S l) : RdP S l := by
  induction l generalizing S with
  | nil => trivial
  | cons op l ih =>
    exact ⟨h.1,ih (h.2.mono (fun x hx => hx.symm))⟩

theorem rebuild_tail {o blk r x : Nat} {sof : Option SoftPart} {a b t : Need} {s s' : GenSf TM}
    (hb : sof = none → blk = o) (hd : s.g.drop = false) (hp : HoonMap.get s.sofp o = sof)
    (ht : sof ≠ none → ∃ d, t = .this d)
    (h : sureLoopS o blk sof none x (.both r a b) t s = some ((),s')) :
    ∃ K F, SureSh blk sof s s' K [] F ∧
      (∀ y, List.count y (dsts K) = List.count y (flattenNeed t) + List.count y F) ∧
      RdP (SureG (.both r a b) none) K := by
  cases sof with
  | none =>
    obtain ⟨K,Q,F,S,H,R,-⟩ := sureLoopS_sh hb _ _ _ _ _ _ _ h hd hp
    obtain rfl := S.noq rfl
    exact ⟨_,_,S,H,R⟩
  | some p =>
    obtain ⟨d,rfl⟩ := ht (by simp)
    simp only [sureLoopS] at h
    split at h
    · cases h
    · exact ⟨_,_,sureSh_addOps _ h hd,fun y => rfl,
        ⟨fun y hy => by rw [reads_mov hy]; exact .inl List.mem_cons_self,trivial⟩⟩

theorem rebuild_sh {o blk x : Nat} {sof : Option SoftPart} {a b t : Need} {s s' : GenSf TM}
    (hb : sof = none → blk = o) (hd : s.g.drop = false) (hp : HoonMap.get s.sofp o = sof)
    (hc : Complete (needToOrd (.pair a b))) (ht : sof ≠ none → ∃ d, t = .this d)
    (hlt : ∀ i ∈ flattenNeed (.pair a b), i < s.g.re)
    (h : rebuildS o blk sof x a b t s = some ((),s')) :
    LoopSh blk sof (.pair a b) none t s s' := by
  obtain ⟨ops,r,G,hg,ho,-⟩ := rebuild_regs hc 1 Sock.dunno s.g
  unfold rebuildS at h
  obtain ⟨⟨wal,ls,i⟩,_,hl,h⟩ := coBind h
  obtain ⟨G',hg',rfl⟩ := coLift hl
  rw [hg] at hg'; cases hg'
  obtain ⟨_,v,h₁,h₂⟩ := coBind (x := sureLoopS o blk sof none x (.both r a b) t)
    (f := fun _ => liftS (addOps blk ops)) (s := ⟨G,s.soft,s.sofp⟩) (r := ((),s')) h
  obtain ⟨_,_,D,hD,hnd,hfr,hrd,hr⟩ := softCons_reg _ _ _ _ _ _ _ _ hg hlt
  have ed : dsts ops = D := by
    have e := congrArg List.reduceOption hD
    simpa [List.reduceOption, List.filterMap_map, Function.comp_def,dsts] using e
  have E : G = {s.g with re := G.re} := by obtain ⟨_,_,rfl⟩ := ho; rfl
  have U := sureSh_re blk sof E ho.le hnd hfr
  obtain ⟨K,F,S,H,R⟩ := rebuild_tail hb (U.drop.trans hd) hp ht h₁
  have A := sureSh_addOps sof h₂ (S.drop.trans (U.drop.trans hd))
  have X := (U.trans S).trans A
  simp only [List.append_nil] at X
  refine ⟨_,_,_,X,fun y => ?_,RdP.append (hrd.rdp.mono fun _ h => .inl h) (R.mono ?_),by simp⟩
  · simp only [dsts_append,List.count_append,ed,H,reqRegs,List.flatMap_nil,List.count_nil]
    omega
  · rintro i (hi|⟨_,h,_⟩)
    · rcases List.mem_cons.mp hi with rfl|hi
      · rw [ed]; exact hr.symm.imp id Or.inl
      · exact .inr (.inl hi)
    · cases h

theorem workerLoopS_sh {o blk : Nat} {sof : Option SoftPart} (hb : sof = none → blk = o) :
    ∀ (nd : Need) (x : Nat) (tgt : Need) (s s' : GenSf TM),
      workerLoopS o blk sof x nd tgt s = some ((), s') → s.g.drop = false → HoonMap.get s.sofp o = sof →
      Complete (needToOrd nd) → (sof ≠ none → Tree (needToOrd tgt)) →
      (∀ y ∈ flattenNeed nd, y < s.g.re) → LoopSh blk sof nd none tgt s s' := by
  intro nd
  induction nd with
  | none | both | lax => intro _ _ _ _ _ _ _ hc; cases hc
  | this r =>
    intro x tgt s s' h hd hp _ _ _
    simp only [workerLoopS] at h
    exact sureLoopS_sh hb _ _ _ _ _ _ _ h hd hp
  | pair p q ihp ihq =>
    intro x tgt s s' h hd hp hc ht hlt
    have gp : ∀ y, SureG p none y → SureG (.pair p q) none y :=
      sureG_down (up := none) (k := 2) fun y hy => List.mem_append_left _ hy
    have gq : ∀ y, SureG q none y → SureG (.pair p q) none y :=
      sureG_down (up := none) (k := 3) fun y hy => List.mem_append_right _ hy
    have hl : ∀ y ∈ flattenNeed p, y < s.g.re := fun y hy => hlt _ (List.mem_append_left _ hy)
    have hr : ∀ y ∈ flattenNeed q, y < s.g.re := fun y hy => hlt _ (List.mem_append_right _ hy)
    have C : Complete (needToOrd p) ∧ Complete (needToOrd q) := by cases hc; constructor <;> assumption
    cases tgt with
    | none =>
      simp only [workerLoopS] at h
      cases h
      exact LoopSh.nil s rfl
    | this d =>
      simp only [workerLoopS] at h
      exact rebuild_sh hb hd hp hc (fun _ => ⟨_,rfl⟩) hlt h
    | both d th tt =>
      simp only [workerLoopS] at h
      exact rebuild_sh hb hd hp hc (fun hs => by cases ht hs) hlt h
    | pair tp tq =>
      simp only [workerLoopS] at h
      obtain ⟨u1, s1, e1, h⟩ := coBind h
      have L1 := ihp _ _ _ _ e1 hd hp C.1 (fun hs => by cases ht hs; assumption) hl
      obtain ⟨K1, Q1, F1, S1, -⟩ := id L1
      have L2 := ihq _ _ _ _ h (S1.drop.trans hd) (by rw [S1.sofp]; exact hp) C.2
        (fun hs => by cases ht hs; assumption) (fun y hy => Nat.lt_of_lt_of_le (hr y hy) S1.re)
      exact LoopSh.seq L1 L2 (fun a => List.count_append) gp gq
    | lax g r th tt =>
      simp only [workerLoopS] at h
      obtain ⟨u0, s0, e0, h⟩ := coBind h
      have L0 : LoopSh blk sof (Need.pair p q) none (Need.pair (Need.this g) (Need.this r)) s s0 :=
        LoopSh.ops e0 hd (fun a => rfl) (RdP.of_noreads (noreads_laxParts g r))
      obtain ⟨K0, Q0, F0, S0, -⟩ := id L0
      have hd0 := S0.drop.trans hd
      have hp0 : HoonMap.get s0.sofp o = sof := by rw [S0.sofp]; exact hp
      obtain ⟨u1, s1, e1, h⟩ := coBind h
      have L1 := ihp _ _ _ _ e1 hd0 hp0 C.1 (fun hs => by cases ht hs)
        (fun y hy => Nat.lt_of_lt_of_le (hl y hy) S0.re)
      obtain ⟨K1, Q1, F1, S1, -⟩ := id L1
      have L2 := ihq _ _ _ _ h (S1.drop.trans hd0) (by rw [S1.sofp]; exact hp0) C.2
        (fun hs => by cases ht hs) (fun y hy => Nat.lt_of_lt_of_le (hr y hy) (Nat.le_trans S0.re S1.re))
      have L12 : LoopSh blk sof (Need.pair p q) none (Need.pair th tt) s0 s' :=
        LoopSh.seq L1 L2 (fun a => List.count_append) gp gq
      refine LoopSh.seq L0 L12 (fun a => ?_) (fun _ h => h) (fun _ h => h)
      show List.count a (g :: r :: (flattenNeed th ++ flattenNeed tt)) =
        List.count a ([g] ++ [r]) + List.count a (flattenNeed th ++ flattenNeed tt)
      simp only [List.count_append, count_cons', List.count_nil]
      omega

theorem workerSureS_sh {ned : Need} {o : Nat} {sur : Sure LS} {less : Cape} {s s' : GenSf TM} {u : Unit}
    (h : workerSureS ned o sur less s = some (u, s')) (hd : s.g.drop = false)
    (hcpl : Complete (needToOrd ned)) (ht : TreeAt s.sofp o sur) (hlt : ∀ i ∈ flattenNeed ned, i < s.g.re) :
    ∃ K Q F, SureSh (coBlk (HoonMap.get s.sofp o) o) (HoonMap.get s.sofp o) s s' K Q F ∧
      (∀ a, List.count a (dsts K) + List.count a (reqRegs Q) =
        List.count a (flattenNeed sur.ned) + List.count a F) ∧
      RdP (· ∈ flattenNeed ned) K ∧ ∀ q ∈ Q, q.1 ∈ flattenNeed ned := by
  obtain ⟨lok,opn,pre,tgt,lop,g2,s3,_,hl,hop,hg2,hn,e3,h⟩ := workerSureS_parts h
  obtain ⟨hpre,hcp⟩ := laxOpen_sh ned sur.ned (looks lok)
  rw [hop] at hpre hcp
  obtain ⟨eg2, hre2, FL, pmL, ndL, frL, rdL, -⟩ := sureRequireLook_sh _ _ _ _ _ hg2
  have S1 : SureSh (coBlk (HoonMap.get s.sofp o) o) (HoonMap.get s.sofp o) s { s with g := g2 } [] [] FL :=
    sureSh_re _ _ eg2 hre2 ndL frL
  have hd2 : g2.drop = false := by rw [eg2]; exact hd
  have S2 := sureSh_addOps (HoonMap.get s.sofp o) e3 hd2
  have hb : HoonMap.get s.sofp o = Option.none → coBlk (HoonMap.get s.sofp o) o = o := fun e => by rw [e]; rfl
  have tree : HoonMap.get s.sofp o ≠ none → Tree (needToOrd tgt) := by
    intro ne
    cases hp : HoonMap.get s.sofp o with
    | none => contradiction
    | some p => exact (ht p hp).target hl hop hg2
  obtain ⟨KS, Q, FS, S3, cS, rS, qS⟩ := workerLoopS_sh hb ned 1 tgt s3 s' h
    (S2.drop.trans hd2) (by rw [S2.sofp]) hcpl tree
    (fun y hy => Nat.lt_of_lt_of_le (hlt _ hy) (Nat.le_trans hre2 S2.re))
  have S := (S1.trans S2).trans S3
  simp only [List.append_nil] at S
  have gS : ∀ x, SureG ned Option.none x → x ∈ flattenNeed ned := by
    rintro x (hx | ⟨u0, hu, -⟩)
    · exact hx
    · cases hu
  refine ⟨KS ++ (pre ++ lop), Q, FL ++ FS, S, fun a => ?_, ?_, fun q hq => gS _ (qS q hq)⟩
  · have a1 := cS a
    have a2 := pmL.count_eq a
    have a3 := hcp a
    have a3' : List.count a (flattenNeed opn) + List.count a (dsts pre) = List.count a (flattenNeed sur.ned) := a3
    rw [List.count_append, List.count_append] at a2
    have a2' : List.count a (flattenNeed tgt) + List.count a (dsts lop) =
        List.count a (flattenNeed opn) + List.count a FL := a2
    rw [dsts_append, dsts_append]
    simp only [List.count_append]
    omega
  · -- a register of the target that an op of the looks reads is defined by `sure-loop` (at a block); at a
    -- soft label there is no op of the looks
    cases hsf : HoonMap.get s.sofp o with
    | none =>
      refine RdP.append (rS.mono gS) (RdP.append (RdP.of_noreads hpre) (rdL.mono fun x hx => ?_))
      have hQ : Q = [] := S3.noq hsf
      have a1 := cS x
      rw [hQ] at a1
      have hpos : 0 < List.count x (flattenNeed tgt) := List.count_pos_iff.mpr hx
      have e : List.count x (reqRegs []) = 0 := rfl
      have : 0 < List.count x (dsts KS) := by omega
      exact Or.inr (Or.inl (List.count_pos_iff.mp this))
    | some p =>
      rw [hn (by rw [hsf]; rfl)]
      exact RdP.append (rS.mono gS) trivial

theorem worker_ents_sh {ned : Need} {less : Cape} {s0 : GenSf TM} (hcpl : Complete (needToOrd ned))
    (hlt : ∀ i ∈ flattenNeed ned, i < s0.g.re) : ∀ (es : List (LazyEnt LS)) {s s' : GenSf TM}
    {St : List CoStep} {u : Unit}, walkEntsS (fun o sur => workerSureS ned o sur less) es s = some (u, s') →
    s0.g.drop = false → FoldSh ned s0 s St → TreeEnts s0.sofp es →
    ∃ St', FoldSh ned s0 s' (St' ++ St) ∧ St'.map (fun e => (e.o, e.need)) = entPairs es
  | [], s, s', St, u, h, _, hF, _ => by
    cases h
    exact ⟨[], hF, rfl⟩
  | e :: es, s, s', St, u, h, hd, hF, ht => by
    unfold walkEntsS at h
    obtain ⟨u1, s1, e1, h⟩ := coBind h
    obtain ⟨K,Q,F,S,c,r,q⟩ := workerSureS_sh e1 (hF.drop.trans hd) hcpl
      (by rw [hF.sofp]; exact ht e (.head _)) (fun i hi => Nat.lt_of_lt_of_le (hlt _ hi) hF.re)
    obtain ⟨St',hF',hm⟩ := worker_ents_sh hcpl hlt es h hd (hF.step S c r q) (fun y hy => ht y (.tail _ hy))
    refine ⟨St' ++ [⟨e.o, HoonMap.get s.sofp e.o, flattenNeed e.sure.ned, K, Q, F⟩], ?_, ?_⟩
    · rw [List.append_assoc]; exact hF'
    · rw [List.map_append, hm]; simp [entPairs]

theorem workerLazyS_sh {ned : Need} {less : Cape} {o : Nat} {laz : Lazy LS} {s s' : GenSf TM} {u : Unit}
    (h : workerLazyS ned less o laz s = some (u, s')) (hd : s.g.drop = false)
    (hcpl : Complete (needToOrd ned)) (ho : HoonMap.get s.sofp o = none) (ht : TreeEnts s.sofp laz.ents)
    (hlt : ∀ i ∈ flattenNeed ned, i < s.g.re) :
    ∃ St, FoldSh ned s s' St ∧
      St.map (fun e => (e.o, e.need)) = entPairs laz.ents ++ [(o, flattenNeed laz.sure.ned)] := by
  unfold workerLazyS at h
  obtain ⟨u1, s1, e1, h⟩ := coBind h
  obtain ⟨K,Q,F,S,c,r,q⟩ := workerSureS_sh e1 hd hcpl (fun p hp => by rw [ho] at hp; cases hp) hlt
  obtain ⟨St',hF',hm⟩ := worker_ents_sh hcpl hlt laz.ents h hd ((FoldSh.init ned s).step S c r q) ht
  exact ⟨_, hF', by rw [List.map_append, hm]; rfl⟩

end Formalization.SkaModel.Total
