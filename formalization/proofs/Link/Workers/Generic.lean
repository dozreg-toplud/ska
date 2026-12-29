import proofs.generated.ArmParts.WorkerAxes
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_both_n0
import proofs.Link.Workers.Dispatch

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
open Lazy SkaModel.RunSpec SkaModel.Raw

def changed (c : CacheX) (_ : List Bell) (d : CacheX) := Keeps c d
def fixed (_ : CacheX) := ()
def excluded (_ : List Bell) (_ : CacheX) (_ : Unit) := False

theorem laws : GrowLaws Eq changed fixed excluded where
  nil c := .refl c
  app _ _ _ _ _ h k := Keeps.trans h k
  leE _ _ _ _ := rfl
  leB _ _ _ _ _ _ := rfl
  split _ _ _ _ h := False.elim h
  back _ _ _ _ _ _ h := h
  none _ _ h := h

variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {mode : Bool} {k : Nat} {offer : Lay} {n : Nomm}
    {goal : CGoalL LS} {region : List Nat}

theorem same (L j) : RunLawsM Eq (Memo L j) fixed (fun _ => env L j) () where
  le _ _ _ := ⟨fun _ _ h => h,rfl,rfl,rfl,rfl⟩
  drv _ _ := ⟨rfl,rfl,rfl,rfl⟩

theorem runFol_eq : runFol = Gen.RunTrap.formula83 := by
  unfold runFol fastBody runArm battery
  kernel_rfl

abbrev runK := Gen.RunTrap.run_trap_both_n0_context
def fitsRun (x : Noun) := fits Gen.RunTrap.store runK x

theorem fits_run (g : GenSf TM) (ca ls b : Noun) (hd : g.g.drop = false) :
    fitsRun (door g ca ls b) := by
  unfold fitsRun runK door battery state genSfNoun genNoun softFrame pay Coerce.gate compileSccContext
  rw [hd]
  prove_fits

theorem calls_at (L j pend b) : slot? WorkerAxis.payCole (pay (args L j pend) b) = some (FinMap.toNoun Ring.toNoun j.cole) := by
  simp [WorkerAxis.payCole, pay,args,jetsNoun,nock_exec]

theorem code_at (L j pend b) : slot? WorkerAxis.payCode (pay (args L j pend) b) = some (codeTabNoun (codeTabOf L.code)) := by
  simp [WorkerAxis.payCode, pay,args,nock_exec,codeNoun_tab]

theorem lib_at (ls b) : slot? WorkerAxis.payLib (pay ls b) = some Pill.lib := by
  simp [WorkerAxis.payLib, pay,nock_exec]

theorem Valid.less (hL : Valid L) (b m) (h : (codeTabOf L.code).nomm b = some m) : b.less ≠ Sock.void :=
  scan_less hL.inv b m (Shape.codeTab_nomm _ ▸ h)

theorem konst (L j b v) (h : meanKonstC (codeTabOf L.code) b = some v) : (env L j).konst b = v := by
  simp [env,h]

structure Static (L : LongB FinMap) (n : Nomm) : Prop where
  sound : SndD (codeTabOf L.code).nomm 3 n
  means : ∀ bm ∈ meanB n, ∃ v, meanKonstC (codeTabOf L.code) bm = some v

def Result (L : LongB FinMap) (j : JX FinMap Total.Regs) (c : CacheX)
    (r : NextL LS) (u : GenSf TM) (t : Option Tone) :=
  ∃ d, Memo L j d ∧ Keeps c d ∧ t = some (Tone.zero (C (nextNoun r) (state u (cacheNoun d))))

theorem result {c : CacheX} {r : NextL LS} {u : GenSf TM} {s f : Noun}
    (h : Result L j c r u (minkR libP (A 0) [] s f)) :
    ∃ d, Memo L j d ∧ Keeps c d ∧ nock s f = some (C (nextNoun r) (state u (cacheNoun d))) := by
  obtain ⟨d,hm,hk,he⟩ := h
  exact ⟨d,hm,hk,nock_of_minkR he⟩

theorem Linked.cont (h : Linked L j mode k offer n) (pend b : Noun) (goal : CGoalL LS) (region : List Nat)
    (gg : Comp.Gen TM) (soft : TM SoftCall) (sofp : TM SoftPart) (c : CacheX)
    (rs : NextL LS × GenSf TM) (x y z w : Noun)
    (_ : fitsRun (door ⟨gg,soft,sofp⟩ (cacheNoun c) (args L j pend) b))
    (hd : gg.drop = false) (hc : Memo L j c) (he : run L j mode k offer n goal region ⟨gg,soft,sofp⟩ = some rs)
    (hx : x = flag mode) (hy : y = n.toNoun) (hz : z = goalNoun goal) (hw : w = listNoun A region)
    (_ : SndD (codeTabOf L.code).nomm 3 n)
    (_ : ∀ bm ∈ meanB n, ∃ v, meanKonstC (codeTabOf L.code) bm = some v)
    (gul : Noun) (tr : Trace) (Q : Option Tone → Prop)
    (hk : ∀ d asks, changed c asks d → Memo L j d →
      Grow (fun _ : Unit => run L j mode k offer n goal region) ⟨gg,soft,sofp⟩ (fixed d) (excluded asks d) rs →
      Q (some (Tone.zero (C (nextNoun rs.1) (state rs.2 (cacheNoun d)))))) :
    Q (minkR libP gul tr (C (C simple trap) (C Gen.RunTrap.formula83
      (C (C x (C y (C z (C w (layNoun offer))))) (door ⟨gg,soft,sofp⟩ (cacheNoun c) (args L j pend) b)))) trap) := by
  subst x y z w
  obtain ⟨d,hm,ht,hr⟩ := h goal region (g := ⟨gg,soft,sofp⟩) hc hd he pend b
  unfold frame at hr
  rw [runFol_eq] at hr
  rw [minkR_of_nock libP gul tr hr]
  exact hk d [] ht hm ⟨he,fun _ hf => False.elim hf⟩

end
end Formalization.Link.Workers.Run
