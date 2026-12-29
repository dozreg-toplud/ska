import proofs.Link.Workers.Ops

namespace Formalization.Link.Workers.Trim
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Worker SkaModel.Opt
open SkaModel.Raw.RawStGenCheck
attribute [local irreducible] optimizeContext layer2
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
noncomputable section

theorem skim_arm (c : Noun) :
    nock c skim.arm = some (C skim.battery (C (C (A 0) buntGate) c)) := by
  nock_open skim.arm; simp only [nock_exec]; rfl

theorem params (u : SetN) (ps : List Nat) :
    nock (C skim.battery (C (C (listNoun A ps)
      (C in.has.battery (C (A 0) (C in.battery (C (FinMap.setNoun u) layer2))))) layer2))
      skim.battery = some (listNoun A (ps.filter (mask u))) :=
  nock_of_minkR (skim_link libP A (mask u) rfl
    (fun i _ gul tr => minkR_of_nock libP gul tr (has u i)) (A 0) [])

def blN (bl : TM Blob) := HoonMap.toNoun Blob.toNoun bl
def liveN (l : Live) := FinMap.toNoun FinMap.setNoun l

def walkRun (s : Straight TM) (l : Live) (m : Noun) (ks : List Nat) (u : SetN) (out : TM Blob) :=
  nock (walkFrame s.toNoun (liveN l) m (listNoun A ks) (FinMap.setNoun u) (blN out)) walkBody

def env (s : Straight TM) (l : Live) (m : Noun) (ks : List Nat) (u : SetN) (out : TM Blob) (x : Blob) :=
  C edgeBody (C (C (A 0) (A 0))
    (edgeFrame s.toNoun (liveN l) m (listNoun A ks) (FinMap.setNoun u) (blN out) x.toNoun))

theorem walk_step (s : Straight TM) (l : Live) (m : Noun) (k : Nat) (ks : List Nat)
    (out : TM Blob) (u : SetN) (x : Blob) (f : Termin) (ops : List Pole) (u' : SetN)
    (hx : HoonMap.get s.blocks k = some x)
    (hf : nock (finFrame s.toNoun (liveN l) m (listNoun A (k::ks)) (FinMap.setNoun u)
      (blN out) x.toNoun) finExpr = some f.toNoun)
    (nl : ∀ i r z o, f ≠ .lti i r z o)
    (hb : opsRun s.toNoun m (listNoun A (k::ks)) (blN out) (C (listNoun A x.par)
      (C (listNoun Pole.toNoun x.body) f.toNoun)) (env s l m (k::ks) u out x) l
      ((finRegs f).foldl Treap.ins u) x.body.reverse [] =
      some (C (listNoun Pole.toNoun ops) (FinMap.setNoun u'))) :
    walkRun s l m (k::ks) u out =
      walkRun s l m ks u' (HoonMap.put out k ⟨x.par.filter (mask u'),ops,f⟩) := by
  have hg := nock_of_minkR (gotBy_link libP Blob.toNoun _ _ _ (A 0) [] hx)
  have hp := nock_of_minkR (putBy_link libP Blob.toNoun out k ⟨x.par.filter (mask u'),ops,f⟩ (A 0) [])
  have hr := nock_of_minkR (flop_link libP Pole.toNoun x.body (A 0) [])
  unfold walkRun
  conv => lhs; arg 2; unfold walkBody
  simp only [opsRun,opsFrame,env,finFrame,edgeFrame,walkFrame,actGate,context,blN,liveN,
    Straight.toNoun,Blob.toNoun,listNoun] at hf hb hp ⊢
  simp [nock_exec,optimizeContext_layer2,«by».arm_at,«by».got.arm_at,hg,Blob.toNoun,
    hf,rctx_at,regs_at,regs_gate,fin_regs f nl,in.arm_at,in.gas.arm_at,gas_in_arm,gas,
    flop.arm_at,hr,hb,skim.arm_at,skim_arm,in.has.arm_at,params,«by».put.arm_at,hp]

theorem finish_no_lti {bl : TM Blob} {l : Masks} {seen : List Nat} {f f' : Termin}
    (nl : ∀ i r z o, f ≠ .lti i r z o) (h : finish l bl seen f = some f') :
    ∀ i r z o, f' ≠ .lti i r z o := by
  cases f <;> simp [finish,bind,Option.bind_eq_some_iff] at h
  all_goals first | subst f' | obtain ⟨_,_,rfl⟩ := h | obtain ⟨_,_,_,_,rfl⟩ := h
  all_goals first | exact nl | simp

/-- A walk on any suffix, including the evolving output map and live set.
The exit expression is identical to that of the actual trap at nil. -/
theorem walk_link (s : Straight TM) (l : Live) (m : Noun) {ks : List Nat}
    {out bl : TM Blob} {u : SetN} {seen t : List Nat}
    (nl : NoLti s.blocks) (hu : mask u = observed seen)
    (hw : walk (masks l) s.blocks ks out seen = some (bl,t)) :
    ∃ v, mask v = observed t ∧ walkRun s l m ks u out = walkRun s l m [] v bl := by
  induction ks generalizing out u seen with
  | nil =>
    simp [walk] at hw
    obtain ⟨rfl,rfl⟩ := hw
    exact ⟨u,hu,rfl⟩
  | cons k ks ih =>
    simp only [walk,bind,Option.bind_eq_some_iff] at hw
    obtain ⟨x,hx,f,hf,ht⟩ := hw
    have hn := nl k x hx
    have he := fin_link s l m (listNoun A (k::ks)) (blN out) u hu
      (listNoun A x.par) (listNoun Pole.toNoun x.body) hn hf
    obtain ⟨u',hu',hb⟩ := ops_link s.toNoun m (listNoun A (k::ks)) (blN out)
      (C (listNoun A x.par) (C (listNoun Pole.toNoun x.body) f.toNoun)) (env s l m (k::ks) u out x)
      l (gas_mask hu (finRegs f)) x.body.reverse []
    obtain ⟨v,hv,hr⟩ := ih hu' ht
    refine ⟨v,hv,?_⟩
    rw [walk_step s l m k ks out u x f _ u' hx he (finish_no_lti hn hf) hb,hu']
    exact hr

theorem walk_mono_exit (s : Straight TM) (l : Live) (out : TM Blob) (u : SetN) :
    walkRun s l (A 0) [] u out = some (C (A 0) ({s with blocks := out} : Straight TM).toNoun) := by
  unfold walkRun
  conv => lhs; arg 2; unfold walkBody
  simp [walkFrame,context,blN,listNoun,nock_exec,Straight.toNoun]

end
end Formalization.Link.Workers.Trim
