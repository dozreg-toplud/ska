import proofs.generated.ArmParts.EntryAxes
import proofs.Link.Entries.WorkQueue

/-! Discovery and the transfer from the first worklist to the second. -/
namespace Formalization.Link.Entries.Work
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Frame SkaModel.Ana SkaModel.Glue
open SkaModel.Raw.RawStGenCheck SkaModel.Nary Trim SkaModel.Total SkaModel.Opt
noncomputable section

attribute [local irreducible] corB6 corLib layer2
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

def discoverRun (long : Noun) (c : CacheX) (raw : Bodies) (rev : Rev)
    (order todo : List Bell) := nock (discoverFrame long c raw rev order todo) discoverBody

variable (long : Noun) (c : CacheX) (raw : Bodies) (rev : Rev) (order : List Bell)

theorem driver (todo : List Bell) (out : CacheX)
    (h : discoverRun long c Treap.empty Treap.empty [] todo = some (cacheNoun out)) :
    returns compileNaryFol (listNoun Bell.toNoun todo) (compilerCtx long c) (cacheNoun out) := by
  unfold discoverRun discoverFrame at h
  unfold returns
  rw [compileNary_body] at *
  simp [driverBody,nock_exec]
  have hj : jugN (Treap.empty : Rev) = A 0 := State.toNoun_empty _
  simp only [listNoun, hj, State.toNoun_empty,driverBody] at h
  exact h

theorem discover_nil : discoverRun long c raw rev order [] = queueRun long c raw rev order order := by
  have hs := nock_of_minkR (siltT_link libP order (A 0) [])
  change nock (C siltBattery (C (listNoun Bell.toNoun order) layer2)) siltBattery = _ at hs
  unfold discoverRun queueRun
  conv => lhs; arg 2; unfold discoverBody
  simp [queueFrame,discoverFrame,compilerCtx,gSt,listNoun,nock_exec,lib_layer2,silt_arm_at,hs]

theorem has_live (b : Bell) :
    nock (C by.has.battery (C b.toNoun (C by.battery (C (FinMap.toNoun FinMap.setNoun c.rest.live) layer2))))
      by.has.battery = some (flag (Treap.has c.rest.live b)) :=
  nock_of_minkR (hasByT_link libP FinMap.setNoun c.rest.live b (A 0) [])

theorem discover_skip (b : Bell) (q : List Bell) (h : Treap.has c.rest.live b = true) :
    discoverRun long c raw rev order (b :: q) = discoverRun long c raw rev order q := by
  unfold discoverRun
  conv => lhs; arg 2; unfold discoverBody
  simp [discoverFrame,compilerCtx,gSt,cacheNoun,listNoun,nock_exec,lib_layer2,
    by.arm_at,by_arm,by.has.arm_at,has_live c b,h,flag]

theorem cold (r : Option Ring) :
    nock (C biff.battery (C (C (unitNoun Ring.toNoun r)
      (C by.get.battery (C (A 0) (C by.battery (C (A 0) layer2))))) layer2))
      biff.battery = some (A 0) := by
  cases r with
  | none => exact biff_gate_nil _ _
  | some x =>
    simp only [unitNoun,nock_exec]
    have h := nock_of_minkR (getByT_link libP NeedOrd.toNoun
      (Treap.empty : FinMap Noun NeedOrd) x.toNoun (A 0) [])
    rw [Treap.get_empty] at h
    change nock (C by.get.battery (C x.toNoun (C by.battery
      (C (FinMap.toNoun NeedOrd.toNoun (Treap.empty : FinMap Noun NeedOrd)) layer2)))) _ = _ at h
    rw [State.toNoun_empty] at h
    exact h

theorem bell_ctx : slot? EntryAxis.s4ToS9 corLib = some anaTail := by kernel_rfl
theorem bell_at : slot? armtab.«s9/bell».cax anaTail = some armtab.«s9/bell».arm := by kernel_rfl

def record (rev : Rev) (b : Bell) (kids : List Bell) : Rev :=
  kids.foldl (fun r k => putJuB r k b) rev

theorem record_spec (b : Bell) (kids : List Bell) (k a : Bell) :
    Treap.has (getJuB (record rev b kids) k) a = true ↔
      Treap.has (getJuB rev k) a = true ∨ (a = b ∧ k ∈ kids) := by
  induction kids generalizing rev with
  | nil => simp [record]
  | cons x xs ih =>
    change Treap.has (getJuB (record (putJuB rev x b) b xs) k) a = true ↔ _
    have he : Treap.has (getJuB (putJuB rev x b) k) a = true ↔
        Treap.has (getJuB rev k) a = true ∨ (k = x ∧ a = b) := by
      have iff (m : SetB) : Treap.has m a = true ↔ Treap.get m a = some () := by
        rw [Treap.has_iff]; exact ⟨fun ⟨(),h⟩ => h,fun h => ⟨(),h⟩⟩
      rw [iff,iff]
      exact Jug.memJu_putJu (a := rev) (k := x) (v := b) (k' := k) (v' := a)
    rw [ih, he, List.mem_cons]
    rw [or_assoc, and_or_left, and_comm (a := k = x)]

theorem record_fold (b : Bell) (kids : List Bell) :
    kids.foldlM (fun r k => some (putJuB r k b)) rev = some (record rev b kids) := by
  induction kids generalizing rev with
  | nil => rfl
  | cons x xs ih => exact ih (putJuB rev x b)

def rollCtx (kids s rin : Noun) (b : Bell) (q : List Bell) :=
  C kids (C s (C rin (C b.toNoun (discoverFrame long c raw rev order (b::q)))))

theorem record_link (kids : List Bell) (s rin e : Noun) (b : Bell) (q : List Bell) :
    nock (C roll.battery (C (C (listNoun Bell.toNoun kids)
      (C callerBody (C (C e (jugN rev)) (rollCtx long c raw rev order
        (listNoun Bell.toNoun kids) s rin b q)))) layer2)) roll.battery =
      some (jugN (record rev b kids)) := by
  refine nock_of_minkR (roll_link libP Bell.toNoun jugN (fun k r => some (putJuB r k b))
    (fun _ => True) (record_fold rev b kids) rfl rfl trivial (by intros; trivial) ?_ (A 0) [])
  intro k _ acc out _ he gul tr
  cases he
  apply minkR_of_nock
  have hp := nock_of_minkR (putJuT_link libP acc k b (A 0) [])
  change nock (C ju.put.battery (C (C k.toNoun b.toNoun) (C ju.battery (C (jugN acc) layer2)))) _ = _ at hp
  simp [callerBody,rollCtx,discoverFrame,compilerCtx,nock_exec,lib_layer2,ju.arm_at,ju.put.arm_at,hp]

open SkaModel.Bake
theorem discover_fresh (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend : Noun)
    (b : Bell) (q : List Bell) (h : Treap.has c.rest.live b = false)
    (orig s : Straight TM) (c' : CacheX) (ks : List Nat)
    (hc : returns compileFol
      (C b.toNoun (C (C (codeNoun L.code) (C (jetsNoun j pend) (callsNoun L)))
        (C (A 0) (C (cacheNoun c) (A 1))))) compileSccContext (C orig.toNoun (cacheNoun c')))
    (opt : Optimized orig s ks) :
    discoverRun (longNoun L j pend) c raw rev order (b :: q) =
      discoverRun (longNoun L j pend) (mark c' b Treap.empty)
        (Treap.put raw b s) (record rev b (destinations s)) (b :: order) (destinations s ++ q) := by
  have hg := nock_of_minkR (getByB_link libP Ring.toNoun j.cole b (A 0) [])
  have hp := nock_of_minkR (putByB_link libP Straight.toNoun raw b s (A 0) [])
  have hv := nock_of_minkR (putByB_link libP FinMap.setNoun c'.rest.live b Treap.empty (A 0) [])
  rw [State.setNoun_empty] at hv
  have hw := nock_of_minkR (weld_link libP Bell.toNoun (destinations s) q layer2 (A 0) [])
  have hr := record_link (longNoun L j pend) c' raw rev order (destinations s)
    s.toNoun (unitNoun Ring.toNoun (Treap.get j.cole b)) AnaR.bellBunt b q
  have he := edges_run s
  unfold returns at he hc
  simp only [rollCtx,discoverFrame,compilerCtx,gSt,cacheNoun,longNoun,jetsNoun,callsNoun,listNoun] at hr hc
  unfold discoverRun
  conv => lhs; arg 2; unfold discoverBody
  simp [discoverFrame,compilerCtx,gSt,cacheNoun,listNoun,nock_exec,lib_layer2,
    by.arm_at,by_arm,by.has.arm_at,has_live c b,h,flag,longNoun,jetsNoun,by.get.arm_at,hg,
    biff.arm_at,biff.arm,cold,lib_compileSccContext,compile_at,compile_gate,hc,
    lib_optimizeContext,loop_at,loop_gate,opt.gate,edges_at,edges_gate,he,
    bell_ctx,bell_at,AnaR.bell_mold,AnaR.bell_mold_bat,AnaR.bell_mold_bunt,
    roll.arm_at,roll_arm,hr,by.put.arm_at,put_arm,hp,hv,mark,weld.arm_at,weld_arm,hw]
