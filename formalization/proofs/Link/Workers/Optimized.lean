import proofs.Link.Workers.Static
import proofs.Sound.Optimizer.GuardDriver
import proofs.Link.Poke.OptimizeLink
namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 1500000
open Lazy SkaModel.RunSpec SkaModel.Raw
open AtLayout
variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {b : Bell} {p q : Nomm}
  {key : Option Noun} {a : Sock} {offer v : Lay} {z : Worker.Entry} {t sur : NeedOrd} {sf : Bool}
variable {libS : Lib} [LibAt libS]
variable {blQ : Type} {blT : Frame → blQ} {blO : Frame → Frame} {blG : Trace → Prop} [BlurAt blT blO blG]
variable {ans : CallAns} {gul : Noun} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
open SkaModel.QRet Drv PokeM
variable {n : Nomm}
variable {mode : Bool} {nx : NextL LS} {s : GenSf TM} {c : CacheX}

variable {o : Nat} {d : Need} {y : Straight TM} {F : Comp.Gen TM}
open SkaModel.Opt SkaModel.TotOpt
variable {z' : Straight TM} {ks : List Nat}

theorem keeps (h : OptOK y) (ho : Optimized y z' ks) : Opt.Keeps y z' ∧ TotInv z'.blocks := by
  obtain ⟨ρ,L,hI,hJ,hR⟩ := h
  obtain ⟨f,sf,hl⟩ := ho.loop
  exact optLoop_keeps (driverHypK_of (P := passesH sf) (sfuel := sf) pickH_mem rfl rfl trimField_guard)
    f y z' ⟨⟨hJ.1.1,trivial⟩,defFirst_same hJ.2.1,hJ.2.2.1,hJ.2.2.2⟩ hl

theorem checked_entry (h : OptOK y) (ha : StaticAnn y) (ho : Optimized y z' ks)
    {lib : Lib} {vs : List Noun} (hv : vs.length = z'.nargs) :
    EntryAll lib z' vs := by
  have hl : y.nargs ≤ vs.length := Nat.le_of_eq (hv.trans ho.input.2).symm
  intro σ O gul st tr
  exact ((keeps h ho).1.2.2.2 lib σ O gul st vs tr (entryAll_of_ok h ha hl σ O gul st tr)).2

theorem Generated.optimized (h : Generated L j b mode n t nx s) (hP : InvP (gul := gul) L)
    (hL : Valid L) (hm : Memo L j c) (hb : ∃ m, realOf L.code b = some m)
    (hf : Final b t s mode nx y) (ho : Optimized y z' ks) :
    Signature L j b mode z' ∧ countArgs z'.need = some z'.nargs ∧
    SafeWorker z' ks ∧
    Executes j L b n z' gul ans := by
  obtain ⟨starts,ok,sig,ex⟩ := h.straight (ans := ans) hP hL hm hb hf
  obtain ⟨w,ht,_,_⟩ := h.checked (ans := ans) hL hm (code_ok hP) (sound_env hL hP j) (sure_summary hP j)
  have ha := h.static hL w ht hf
  have cnt : countArgs z'.need = some z'.nargs := by rw [ho.input.1,ho.input.2]; exact ok.count
  have keep := keeps ok ho
  have entry : Starts z' := by
    intro x hx
    have h0 := keep.1.2.2.1
    rw [hx,Option.map_some] at h0
    obtain ⟨b,hb,e⟩ := Option.map_eq_some_iff.mp h0.symm
    exact e.symm.trans (starts _ hb)
  obtain ⟨_,ord⟩ := ho.order
  have safe : SafeWorker z' ks :=
    ⟨⟨ho.topoOK,order_reach ord,keep.2.2.1,keep.2.2.2.2⟩,ho.plain,keep.2.1.1.1.2,
      ho.acyclic,entry,fun h => checked_entry ok ha ho h⟩
  refine ⟨by unfold Signature; rw [ho.input.1]; exact sig,cnt,safe,?_⟩
  intro τ O st tr x fuel vs hG hO hx hnom hvs
  rw [ho.input.1] at hvs
  have hl := Option.some.inj (ok.count.symm.trans (split_count _ _ _ hvs))
  have he := entryAll_of_ok (lib := libT) ok ha (Nat.le_of_eq hl) τ O gul st tr
  rw [((keeps ok ho).1.2.2.2 _ _ _ _ _ _ _ he).1]
  exact ex O st tr x fuel vs hG hO hx hnom hvs

end
end Formalization.Link.Workers.Run
