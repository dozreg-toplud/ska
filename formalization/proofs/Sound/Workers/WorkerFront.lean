import proofs.Sound.Optimizer.CelLazy
import proofs.Sound.Workers.WorkerMid

namespace Formalization.SkaModel.Opt
open Nock Formalization.SkaModel.Comp Formalization.SkaModel.Total
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Glue Formalization.SkaModel.Path Formalization.Compiler Formalization.Hoon
open Lazy

set_option maxHeartbeats 1200000

theorem rebuild_front {u : Nat → Nat} {g0 : Comp.Gen TM} {o blk : Nat} {sof : Option SoftPart}
    {x : Nat} {a b t : Need} {s s' : GenSf TM} {un : Unit}
    (h : rebuildS o blk sof x a b t s = some (un,s')) (hF : FrontC u g0 s.g) : FrontC u g0 s'.g := by
  unfold rebuildS at h
  obtain ⟨⟨wal,ops,r⟩,_,hl,h⟩ := coBind h
  obtain ⟨G,hg,rfl⟩ := coLift hl
  cases wal with
  | cons => cases h
  | nil =>
    obtain ⟨_,_,h₁,h₂⟩ := bindS_some (x := sureLoopS o blk sof none x (.both r a b) t)
      (f := fun _ => liftS (addOps blk ops)) (s := ⟨G,s.soft,s.sofp⟩) (r := (un,s')) h
    have hns : NoSplit ops := by
      intro p hp
      have e := softCons_nosplit [] _ _ _ _ _ _ _ _ hg p hp id
      rw [renPole_id id p (fun _ _ => rfl)] at e
      exact e
    exact frontC_lift (condS_nosplit u hns) h₂
      (sureLoopS_front _ _ _ _ _ _ _ h₁ (hF.same (NoB.softConsM _ _ _ _ _ _ _ hg).1))

theorem workerLoop_front {u : Nat → Nat} {g0 : Comp.Gen TM} {o blk : Nat} {sof : Option SoftPart} :
    ∀ (nd : Need) (x : Nat) (tgt : Need) (s s' : GenSf TM) (un : Unit),
      workerLoopS o blk sof x nd tgt s = some (un, s') → FrontC u g0 s.g → FrontC u g0 s'.g := by
  intro nd
  induction nd with
  | pair p q ih jh =>
    intro x tgt s s' un h hF
    cases tgt <;> simp only [workerLoopS] at h
    case none => cases h; exact hF
    case pair =>
      obtain ⟨_,_,h₁,h₂⟩ := coBind h
      exact jh _ _ _ _ _ h₂ (ih _ _ _ _ _ h₁ hF)
    case lax =>
      obtain ⟨_,_,h₀,h⟩ := coBind h
      obtain ⟨_,_,h₁,h₂⟩ := coBind h
      exact jh _ _ _ _ _ h₂ (ih _ _ _ _ _ h₁ (frontC_lift (condS_nosplit u (noSplit_laxParts _ _)) h₀ hF))
    all_goals exact rebuild_front h hF
  | _ =>
    intro x tgt s s' un h hF
    simp only [workerLoopS] at h
    exact sureLoopS_front _ _ _ _ _ _ _ h hF

theorem workerSureS_front {u : Nat → Nat} {g0 : Comp.Gen TM} {ned : Need} {o : Nat} {sur : Sure LS} {less : Cape}
    {s s' : GenSf TM} {un : Unit} (h : workerSureS ned o sur less s = some (un, s')) (hF : FrontC u g0 s.g) :
    FrontC u g0 s'.g := by
  unfold workerSureS at h
  obtain ⟨sof, s0, e0, h⟩ := coBind h
  have e0' : some (HoonMap.get s.sofp o, s) = some (sof, s0) := e0
  cases e0'
  obtain ⟨sane, s0, e0, h⟩ := coBind h
  have es0 : s0 = s := by
    cases hs : HoonMap.get s.sofp o with
    | none =>
      rw [hs] at e0
      cases e0
      rfl
    | some p =>
      rw [hs] at e0
      have e0' : softSane o sur s = some (sane, s0) := e0
      unfold softSane at e0'
      rw [hs] at e0'
      obtain ⟨b, -, eb⟩ := Option.map_eq_some_iff.mp e0'
      cases eb
      rfl
  rw [es0] at h
  by_cases hsn : (!sane) = true
  · rw [ite_eq_left hsn] at h
    cases h
  · rw [ite_eq_right hsn] at h
    obtain ⟨lok, s1, e1, h⟩ := coBind h
    obtain ⟨g1, hg1, rfl⟩ := coLift e1
    obtain ⟨l0, -, el⟩ := Option.map_eq_some_iff.mp hg1
    cases el
    have hpre := laxOpen_nosplit ned sur.ned (looks lok)
    cases hop : laxOpen ned sur.ned (looks lok) with
    | mk opn pre =>
    rw [hop] at hpre
    simp only [hop] at h
    obtain ⟨tl, s2, e2, h⟩ := coBind h
    obtain ⟨tgt, lop⟩ := tl
    obtain ⟨g2, hg2, rfl⟩ := coLift e2
    obtain ⟨eg2, -⟩ := sureRequireLook_sh _ _ _ _ _ hg2
    have hlop := sureRequireLook_nosplit _ _ _ _ _ hg2
    by_cases hcr : ((HoonMap.get s.sofp o).isSome && !(pre ++ lop).isEmpty) = true
    · rw [ite_eq_left hcr] at h
      cases h
    · rw [ite_eq_right hcr] at h
      obtain ⟨u3, s3, e3, h⟩ := coBind h
      have F2 : FrontC u g0 g2 := hF.same (by rw [eg2])
      have F3 := frontC_lift (s := { s with g := g2 }) (condS_nosplit u (noSplit_append hpre hlop)) e3 F2
      exact workerLoop_front _ _ _ _ _ _ h F3

/-- The walk over the entries keeps the fronts. -/
theorem workerEnts_front {u : Nat → Nat} {g0 : Comp.Gen TM} {ned : Need} {less : Cape} :
    ∀ (es : List (LazyEnt LS)) {s s' : GenSf TM} {un : Unit},
      walkEntsS (fun o sur => workerSureS ned o sur less) es s = some (un, s') → FrontC u g0 s.g → FrontC u g0 s'.g
  | [], s, s', un, h, hF => by
    cases h
    exact hF
  | e :: es, s, s', un, h, hF => by
    unfold walkEntsS at h
    obtain ⟨u1, s1, e1, h⟩ := coBind h
    exact workerEnts_front es h (workerSureS_front e1 hF)

/-- **`+coerce-lazy` keeps the fronts.** -/
theorem workerLazyS_front {u : Nat → Nat} {g0 : Comp.Gen TM} {ned : Need} {less : Cape} {o : Nat} {laz : Lazy LS}
    {s s' : GenSf TM} {un : Unit} (h : workerLazyS ned less o laz s = some (un, s')) (hF : FrontC u g0 s.g) :
    FrontC u g0 s'.g := by
  unfold workerLazyS at h
  obtain ⟨u1, s1, e1, h⟩ := coBind h
  exact workerEnts_front laz.ents h (workerSureS_front e1 hF)

theorem workerBody_of_ctx {nex : NextL LS} {s1 s3 : GenSf TM} {nedF : Need} {g2 : Comp.Gen TM} {St : List CoStep}
    {cape : Cape} (X : CoCtx nex s1 s3 nedF g2 St)
    (hco : workerLazyS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3)) : CelBodyW s3.g := by
  have F : FrontC (unproxy s1.g.cond) g2 s3.g :=
    workerLazyS_front (s := { s1 with g := g2 }) hco (frontC_refl _ g2)
  intro o b i p r hb hp hs
  rw [X.cond3] at hp ⊢
  obtain ⟨b1, h1, rfl⟩ := X.blk3 hb
  obtain ⟨b0, K, h0, eK, cK⟩ := F o _ hb
  have h0' : HoonMap.get s1.g.blocks o = some b0 := by
    rw [X.g2e] at h0
    exact h0
  rw [h1] at h0'
  cases h0'
  have eKK : K = coP St o := by
    have e : coP St o ++ b1.body = K ++ b1.body := congrArg Blob.body eK
    exact (List.append_cancel_right e).symm
  subst eKK
  have nd : (dsts (coP St o)).Nodup := List.nodup_iff_count.2 fun a => by
    have h1 := coD_ops_req St o 0 a
    have h2 := X.dOne a
    omega
  have fx : ∀ x ∈ dsts (coP St o), unproxy s1.g.cond x = x := by
    intro x hx
    have hn := X.newFix ((X.dClass (mem_coD_ops hx)).imp id fun h => Nat.le_trans X.re2 h)
    unfold unproxy
    rw [hn]
  have G : GuardIn ((coP St o).map (renPole (unproxy s1.g.cond)) ++ b1.body.map (renPole (unproxy s1.g.cond))) :=
    guardIn_front (guardIn_of_splitsIn (cK nd fx _)) (fun i p s hp hs => X.hP.cel o b1 i p s h1 hp hs)
  have eb : (addB (coP St o) b1).body.map (renPole (unproxy s1.g.cond)) =
      (coP St o).map (renPole (unproxy s1.g.cond)) ++ b1.body.map (renPole (unproxy s1.g.cond)) := List.map_append
  rw [eb] at hp ⊢
  exact G i p r hp hs
end Formalization.SkaModel.Opt
