import proofs.Sound.Workers.WorkerSim
import proofs.Sound.Workers.WorkerMid
import proofs.Sound.Compile.FinBake
import proofs.Total.PreStraight

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy Worker

variable {libS : Lib} [LibAt libS]
variable {blQ : Type} {blT : Frame → blQ} {blO : Frame → Frame} {blG : Trace → Prop} [BlurAt blT blO blG]
variable {σ : Type} {gul : Noun} {s u : GenSf TM} {o r : Nat} {need : Bell → Option NeedOrd}
    {G : Comp.Gen TM} {nd : Need}
set_option maxHeartbeats 1200000

theorem back_free (h : Total.StraightPre G o) {k b} (hb : HoonMap.get G.blocks k = some b) :
    o ∉ finTargets b.fin := by
  rw [finTargets_getJmps]
  intro ht
  obtain ⟨j,hj,e⟩ := List.mem_map.mp ht
  exact h.entry k b hb _ (Total.getJmps_chaseJmps (h.nolti k b hb) hj) e

theorem ReadySoft.leaves (D : ReadySoft need u o) (hs : softDone softEmit TreapMap.tap u = some G)
    (hp : Total.StraightPre G o) (hm : Total.MidN G o (flattenNeed nd) (fun _ => [])) :
    DoneLeaves G nd o := by
  have hok := softDone_ofGen (st := ⟨u.g,u.soft,HoonMap.empty⟩) D.all.sok (g' := G) hs
  refine ⟨hok.nodrop,fun _ h => (hm.given.2.1 _ h).1,fun _ _ h => back_free hp h,hp.zero,
    fun k b hb ht => ?_,hm.ent,hok⟩
  have hh := hp.chase.tgt k b hb 0 ht
  rw [hp.zero] at hh; cases hh

theorem ReadySoft.coerceLaw {less : Sock} {nx : NextL LS}
    (D : ReadySoft need u nx.th.there) (hlt : nx.th.there < u.g.bo)
    (h : CoerceSim (gul := gul) less s nx nd u) :
    CoerceLaw1 (gul := gul) less s nx nd u := by
  let u' : GenSf TM := ⟨u.g,u.soft,HoonMap.empty⟩
  have h' : CoerceSim (gul := gul) less s nx nd u' := h
  have d : DoneAt need u' nx.th.there := ⟨D.all,D.start,hlt⟩
  exact coerceLaw1_of_sim (s3 := u') h' D.all.ok d

theorem runFrom_request (O : Oracle σ) (st : σ) (tr : Trace)
    (hp : Total.StraightPre G o) (hpar : ∃ b, HoonMap.get G.blocks o = some b ∧ b.par = [])
    (q : Req) (he : q.o = o) {m a : Regs} (h : fillReq m q = some a) :
    runFrom O (unpM G) [q] gul st m tr (jmp0 o) = runFrom O (unpM G) [] gul st a tr (jmp0 o) := by
  obtain ⟨b,hb,par⟩ := hpar
  have h3o : HoonMap.get (unpM G) o = some (renBlob (unproxy G.cond) b) := by rw [get_unpM,hb]; rfl
  have hnb : ∀ k b, HoonMap.get (unpM G) k = some b → ∀ t ∈ finTargets b.fin, t ≠ o := by
    intro k b hb t ht e
    rw [get_unpM] at hb
    cases hk : HoonMap.get G.blocks k with
    | none => rw [hk] at hb; cases hb
    | some b0 =>
      rw [hk] at hb; cases hb
      have ht' : t ∈ finTargets (renFin (unproxy G.cond) b0.fin) := ht
      rw [finTargets_renFin] at ht'
      exact back_free hp hk (e ▸ ht')
  have hpar' : (renBlob (unproxy G.cond) b).par = [] := by simp [renBlob, par]
  refine runFrom_step_rel (R := Same) (J := fun j => j.there ≠ o) h3o h3o ?_ ?_
  · show ORel _ _ (blockStep O gul _ ([q].filter (·.o == o)) st m tr ⟨[],o⟩)
      (blockStep O gul _ _ st a tr ⟨[],o⟩)
    have e : [q].filter (·.o == o) = [q] := by simp [he]
    rw [e,List.filter_nil,blockStep_nopar _ _ _ hpar',blockStep_nopar _ _ _ hpar']
    have hfill : ∀ b, blockRest O gul b [q] st tr m = blockRest O gul b [] st tr a := by
      intro b
      simp [blockRest,h]
    rw [hfill]
    refine (blockRest_same O gul _ [] st tr (Same.refl a)).mono (fun _ _ hx => hx) (fun i hi => ?_)
    refine hnb o _ h3o i.there ?_
    rw [finTargets_getJmps]
    exact List.mem_map_of_mem hi
  · intro st1 a a' tr1 j1 hR hJ
    refine runFrom_sim (fun j => j.there ≠ o) Same ?_ st1 a a' tr1 j1 hJ hR
    intro j hj st m m' tr hS
    have e : [q].filter (·.o == j.there) = [] := by simp [he,Ne.symm hj]
    rw [e,List.filter_nil]
    cases hb : HoonMap.get (unpM G) j.there with
    | none => trivial
    | some b =>
      simp only [Option.bind_some]
      refine (blockStep_same O gul b _ st tr j hS).mono (fun _ _ hx => hx) (fun i hi => ?_)
      refine hnb j.there _ hb i.there ?_
      rw [finTargets_getJmps]
      exact List.mem_map_of_mem hi

def singleReq (o r : Nat) (x : Noun) : Req :=
  ⟨o,⟨.this r,HoonSet.empty⟩,x,whole⟩

theorem ReadySoft.unary_run (D : ReadySoft need u o) (w : WorkerWalk need u (unaryArg o r))
    (hs : softDone softEmit TreapMap.tap u = some G) (hp : Total.StraightPre G o)
    (hpar : ∃ b, HoonMap.get G.blocks o = some b ∧ b.par = [])
    (O : Oracle σ) (st : σ) (tr : Trace) (hB : OracleTrace O) (x : Noun) {m : Regs}
    (hm : fillNeed whole (.this r) x HoonMap.empty = some m)
    {t : Tone} (hrun : RunS (gul := gul) (World.enter O st tr) u (jmp0 o) [singleReq o r x] = some t) :
    ∃ t', (runFrom O (unpM G) [] gul st m tr (jmp0 o)).map (·.1) = some t' ∧
      blur (some t) = blur (some t') := by
  let q := singleReq o r x
  have R := w.post.workerPre w.entries
  have hl : o < u.g.bo := R.thLt
  have he : HoonMap.get u.sofp q.o = none := R.thNoLab
  have regs : ∀ z ∈ [q], ∀ y ∈ flattenNeed z.sur.ned, y < u.g.re := by
    intro z hz y hy
    rw [List.mem_singleton.mp hz] at hy
    exact R.regs y (List.mem_append.mpr (.inl hy))
  have pr : RecPre u (jmp0 o) [q] := by
    refine ⟨regs,fun z hz h => ?_,List.pairwise_singleton _ _,hl,fun _ h => by cases h⟩
    rw [List.mem_singleton.mp hz,he] at h; cases h
  have rec0 : softRecord ([q] ++ (World.enter O st tr).frames) u (World.enter O st tr).store [] =
      some (u,[q],HoonMap.empty) := by
    change softRecord [q] u HoonMap.empty [] = _
    simp [softRecord,he]
  have ok : DoneOK need (World.enter O st tr) u (jmp0 o) [q] := by
    apply doneOK_of
    intro sR rq m' e
    rw [rec0] at e; cases e
    refine ⟨D.all,⟨fun z hz => ?_,regs,fun z hz k c hc => ?_⟩,hl,D.start⟩
    · rw [List.mem_singleton.mp hz]; exact hl
    · rw [List.mem_singleton.mp hz]; exact R.thFree k c hc
  have hcl : Closes (World.enter O st tr) u [q] = true := by rw [Closes,rec0]; simp [hs]
  obtain ⟨t',ht',eq⟩ := soft_done_rec (gul := gul) _ _ _ _ w.post.ok pr ok hcl hB t hrun
  unfold Run at ht'
  rw [rec0] at ht'
  simp only [Option.bind_some,hs] at ht'
  have hq : fillReq HoonMap.empty q = some m := by
    simpa [q,singleReq,fillReq,toList_empty] using hm
  rw [← runFrom_request (gul := gul) O st tr hp hpar q rfl hq]
  exact ⟨t',ht',eq⟩

theorem WorkerWalk.kerf_run {nx : NextL LS} (w : WorkerWalk need s nx)
    (hk : kerfS nx s = some ((o,r),u))
    (O : Oracle σ) (st : σ) (tr : Trace) (hG : traceG tr) (x : Noun) :
    RunS (gul := gul) (World.enter O st tr) u (jmp0 o) [singleReq o r x] =
    RunS (gul := gul) (World.enter O st tr) s nx.th (about x nx.th.there nx.laz whole) := by
  have hw : WOld (World.enter O st tr) s [nx.laz] := by
    refine ⟨fun k y he => ?_,fun _ he => (by cases he),hG⟩
    rw [show HoonMap.get (World.enter O st tr).store k = none from HoonMap.get_empty k] at he
    cases he
  have K := kerf_lawS (gul := gul) (laz := nx.laz) (th := nx.th) hk w.post.ok
    (Post.goalN (goal := .done) stOK_gen0 trivial w.post) w.post.keys
    (fun q hq => (EntClass.piece need).sh _ _ (w.entries q hq)) w.post.norm w.post.normB
  have he := K.run (World.enter O st tr) x whole [] hw
    (fun _ h => by cases h) (List.pairwise_singleton _ _) (fun _ _ _ _ h => by cases h)
  simpa [riders,about,RunSpec.entries,ofSure,singleReq] using he

end Formalization.SkaModel.RunSpec
