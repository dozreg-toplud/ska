import proofs.Link.Workers.TotalEnv
import proofs.Link.Workers.Optimized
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

def StaticCode (L : LongB FinMap) := ∀ (lib : Lib) (gul : Noun), @InvPS lib ⟨⟩ FinMap _ L gul

variable {mode : Bool} {nx : NextL LS} {s : GenSf TM} {c : CacheX}
    {y z str : Straight TM} {ks : List Nat} {l : Masks} {N M : Needs}

/-- Semantic record for one optimized body, before its final mask walk. -/
structure Compiled (L : LongB FinMap) (j : JX FinMap Total.Regs)
    (b : Bell) (mode : Bool) (z : Straight TM) (ks : List Nat) : Prop where
  sig : Signature L j b mode z
  count : countArgs z.need = some z.nargs
  safe : SafeWorker z ks
  law : ∃ n, Cold.model L j b = some n ∧ ∀ x vs, SkaModel.Fits b.less x →
    split z.need x = some vs → ∀ gul, AllRuns (env L j) (codeTabOf L.code).nomm n z x vs gul

theorem Generated.compiled (h : Generated L j b mode n t nx s) (stat : StaticCode L)
    (hL : Valid L) (hm : Memo L j c) (hb : ∃ m, realOf L.code b = some m)
    (hf : Final b t s mode nx y) (ho : Optimized y z ks) : Compiled L j b mode z ks := by
  haveI : LibAt libP := ⟨⟩
  obtain ⟨sig,cnt,safe,_⟩ := h.optimized (ans := CallAns.ref (codeTabOf L.code).nomm (A 0))
    (stat libP (A 0)).invP hL hm hb hf ho
  refine ⟨sig,cnt,safe,n,h.inlined,?_⟩
  intro x vs hx hs gul lib' Q blT blO blG I ans σ O st tr fuel hG hO hnom
  haveI : LibAt lib' := ⟨⟩
  obtain ⟨_,_,_,law⟩ := h.optimized (ans := ans) (stat lib' gul).invP hL hm hb hf ho
  exact law O st tr x fuel vs hG hO hx hnom hs

theorem Compiled.contract (h : Compiled L j b mode z ks) (stat : StaticCode L)
    (hL : Valid L) (tables : Tables l N M (codeTabOf L.code).nomm (env L j).need)
    (d : NeedOrd) (hentry : ∀ x ws, (if mode then some [x] else split d x) = some ws →
      ∃ vs, split z.need x = some vs ∧ @Agrees libP ⟨⟩ l z str vs ws) :
    BellContractAt libP M b mode {str with need := d} := by
  haveI : LibAt libP := ⟨⟩
  obtain ⟨n,hn,law⟩ := h.law
  intro x hx ws hws
  obtain ⟨vs,hvs,ag⟩ := hentry _ _ hws
  have hm : ∀ (gul : Noun), ∀ N0, N ≤ N0 →
      @MeanFrames _ (standH libP N0) (standHO libP N0) (Stands libP N0) (blurStandH libP N0)
        (env L j) (codeTabOf L.code).nomm :=
    fun gul _ le => frames_total (stat libP gul) hL j (fun a d hd => le a false d (tables.args _ _ hd))
  have hP := (stat libP (A 0)).invP
  have both : ContractFwdAt libP M (slackOf mode) x b.fol ws str ∧
      ContractBwd libP M x b.fol ws str := by
    constructor
    · apply contractFwd_of_at
      intro gul
      exact tables.forward (code_ok hP) (complete_env hP j).bell (inlined_annot hP hn) hx
        (hm gul) (law _ _ hx hvs gul libP) ag _
    · apply contractBwd_of_at
      intro gul
      exact tables.backward (calls_total (stat libP gul) hL j) (code_ok hP) (inlined_annot hP hn) hx
        (hm gul) (law _ _ hx hvs gul) ag
  simpa only [ContractFwdAt, ContractBwd, execEntry_runFrom] using both

end
end Formalization.Link.Workers.Run
