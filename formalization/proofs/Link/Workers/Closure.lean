import proofs.Link.Workers.BellOps
import proofs.Link.Workers.Trimmed
import proofs.Total.StrClosedGlue
namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 550000
open Lazy SkaModel.RunSpec SkaModel.Raw
open AtLayout
variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {b : Bell} {t : NeedOrd}
variable {libS : Lib} [LibAt libS] {gul : Noun}
open SkaModel.QRet Drv PokeM
variable {n : Nomm}
open SkaModel.BL
variable {mode : Bool} {nx : NextL LS} {s : GenSf TM} {r : Product} {y : Straight TM}
    {P : Bell → Prop} {l : Masks} {bl out result : TM Blob}

theorem Generated.bells (h : Generated L j b mode n t nx s)
    (hf : Final b t s mode nx y) : BellsB (Has L) y.blocks := by
  have hn := nommOK_of_callB (P := Has L) _ h.closed
  have hi : InvS (Has L) s := ((ok_runWorker L j mode (Total.nsz n) (input mode t)
    n hn .done (OkTriv.triv _ _) [] (OkTriv.triv _ _)).keep start _ s h.built
      ⟨BellsB.empty _,SoftB.empty _⟩).1
  cases hf with
  | @unary nex o r u G _ hk hs hy =>
    have hu := ((ok_kerfS (Map := TM) (P := Has L) nx (OkTriv.triv _ _)).keep s _ _ hk hi).1
    exact toStraightF_bells (softDone_bells (fun m i c => (TreapMap.mem_tap m i c).mp) hu hs) hy
  | @split cape dat laz o nd G d imm u H F _ he ha hd hl hs hop hy =>
    have hg := ((ok_needOrdAllocRegs (Map := TM) (P := Has L) t trivial).keep _ _ _ ha hi.1).1
    have hu := ((ok_workerLazyS (P := Has L) nd trivial cape trivial o trivial laz (OkTriv.triv _ _)).keep
      {s with g := G} _ _ hl ⟨hg,hi.2⟩).1
    have hh := softDone_bells (fun m i c => (TreapMap.mem_tap m i c).mp) hu hs
    have hF := ((ok_addOps (P := Has L) (Map := TM) o trivial (loads imm)
      (fun p hp => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp; trivial)).keep H _ F hop hh).1
    exact toStraightF_bells hF hy

theorem Built.bells (h : Built L j b mode r) : BellsB (Has L) r.out.blocks := by
  obtain ⟨n,t,nx,s,hg,hf⟩ := h.gen
  obtain ⟨f,sf,hl⟩ := h.opt.loop
  exact ok_optLoop f trivial _ (ok_passesH sf) f trivial _ (hg.bells hf) _ hl

theorem Built.closed (h : Built L j b mode r) : ∀ a, r.raw.Calls a → Has L a := by
  rintro a ⟨i,x,hx,he⟩
  obtain ⟨hf,hp⟩ := h.bells i x hx
  rcases List.mem_append.mp he with ht|ho
  · have ht' := Option.mem_toList.mp ht
    generalize x.fin = f at hf ht'
    cases f <;> simp only [termEdge,Option.some.injEq,reduceCtorEq] at ht' <;> subst a <;> exact hf
  · obtain ⟨p,hp',e⟩ := List.mem_filterMap.mp ho
    have good := hp p hp'
    cases p <;> simp only [poleEdge,Option.some.injEq,reduceCtorEq] at e <;> subst a <;> exact good

theorem body_closed (l : Masks) (ops acc : List Pole) (saw : List Nat)
    (h : ∀ p ∈ ops, opOK P p) (ha : ∀ p ∈ acc, opOK P p) :
    ∀ p ∈ (Worker.body l ops acc saw).1, opOK P p := by
  induction ops generalizing acc saw with
  | nil => exact ha
  | cons p ps ih =>
    rw [Worker.body]
    have ht : ∀ q ∈ ps, opOK P q := fun q hq => h q (List.mem_cons_of_mem _ hq)
    split
    · exact ih _ _ ht ha
    · apply ih _ _ ht
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hk
      · have hh := h p List.mem_cons_self
        cases p <;> exact hh
      · exact ha q hk

theorem finish_closed {f g : Termin} {saw : List Nat} (hf : finOK P f)
    (h : Worker.finish l bl saw f = some g) : finOK P g := by
  cases f <;> simp [Worker.finish,bind,Option.bind_eq_some_iff] at h
  all_goals first
    | subst g; exact hf
    | obtain ⟨_,_,rfl⟩ := h; trivial
    | obtain ⟨_,_,_,_,rfl⟩ := h; trivial

theorem walk_closed {ks saw seen : List Nat} (h : BellsB P bl) (ha : BellsB P out)
    (hw : walk l bl ks out saw = some (result,seen)) : BellsB P result := by
  induction ks generalizing out saw with
  | nil => cases hw; exact ha
  | cons k ks ih =>
    rw [walk] at hw
    obtain ⟨x,hx,hw⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨f,hf,hw⟩ := Option.bind_eq_some_iff.mp hw
    have hb := h k x hx
    refine ih (BellsB.put ha ?_) hw
    exact ⟨finish_closed hb.1 hf,body_closed _ _ _ _ (fun _ hp => hb.2 _ (List.mem_reverse.mp hp))
      (fun _ h => nomatch h)⟩

theorem Trimmed.bells (h : Trimmed l r mode y) (a : Built L j b mode r) : BellsB (Has L) y.blocks := by
  obtain ⟨bl,seen,hs,hy⟩ := h
  have hh := walk_closed a.bells (BellsB.empty _) hs
  split at hy
  · subst y; exact hh
  · obtain ⟨cut,_,rfl,_⟩ := hy
    intro i x hx
    change HoonMap.get (mapVals _ bl) i = some x at hx
    rw [get_mapVals] at hx
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨hf,ho⟩ := hh i p hp
    constructor
    · change finOK _ (renFin _ p.fin)
      generalize p.fin = f at *
      cases f <;> exact hf
    · intro op hop
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hop
      exact renPole_ok _ (ho q hq)

theorem switch_closed {z : Straight TM} {k : Nat} (h : BellsB P y.blocks)
    (hs : finishG (passesH k).switch y = some z) : BellsB P z.blocks := by
  obtain ⟨bl,hb,rfl⟩ := Option.map_eq_some_iff.mp hs
  exact ok_switchChains k trivial _ h _ hb

theorem dire_of_closed (h : BellsB P y.blocks) : StraightDire P y := by
  intro i x hx
  obtain ⟨hf,ho⟩ := h i x hx
  refine ⟨fun p hp => ⟨fun a ha => ?_,fun a ha => ?_⟩,fun a ha => ?_⟩
  · cases p <;> simp only [poleBell,Option.some.injEq,reduceCtorEq] at ha <;> subst a <;> exact ho _ hp
  · cases p <;> simp only [poleMeafBell,Option.some.injEq,reduceCtorEq] at ha <;> subst a <;> exact ho _ hp
  · generalize x.fin = f at ha hf
    cases f <;> simp only [finBell,Option.some.injEq,reduceCtorEq] at ha <;> subst a <;> exact hf
