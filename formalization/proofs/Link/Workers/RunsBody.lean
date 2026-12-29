import proofs.Link.Workers.Enter
import proofs.Sound.Workers.WorkerClose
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

variable {σ : Type} {G F : Comp.Gen TM} {o r : Nat} {u : GenSf TM}

def RunsBody (j : JX FinMap Total.Regs) (L : LongB FinMap) (b : Bell) (n : Nomm)
    (G : Comp.Gen TM) (o : Nat) (d : Need) (gul : Noun) (ans : CallAns) : Prop :=
  ∀ {τ : Type} (O : Oracle τ) (st : τ) (tr : Trace) (x : Noun) (fuel : Nat) (m : RunSpec.Regs),
    traceG tr → OracleAtA O ans gul (codeTabOf L.code).nomm (env L j) fuel 0 →
    SkaModel.Fits b.less x → (nommA libT gul ans fuel tr x n).isSome = true →
    fillNeed whole d x HoonMap.empty = some m →
    RunSpec.blur ((runFrom O (unpM G) [] gul st m tr (jmp0 o)).map (·.1)) =
      RunSpec.blur (nommA libT gul ans fuel tr x n)

theorem Generated.unary_runs (h : Generated L j b true n t nx s) (hP : InvP (gul := gul) L)
    (hL : Valid L) (hm : Memo L j c) (w : WorkerWalk (env L j).need s nx)
    (hk : kerfS nx s = some ((o,r),u)) (hs : softDone softEmit TreapMap.tap u = some G) :
    RunsBody j L b n G o (.this r) gul ans := by
  have graph := h.graph (.unary hk)
  have wu := w.unary (env := env L j) hk
  have ready := wu.ready (hL.stat j (sndOf (codeTabOf L.code).nomm)).nolax
  obtain ⟨_,he,mid,hp⟩ := graph.finishSoft ready (wu.unaryMid graph.term)
  rw [hs] at he; cases he
  intro τ O st tr x fuel m hG hO hx hnom hf
  have he := h.enter hP hL hm O st tr x fuel whole hG hO hx (by simp) hnom
  rw [← w.kerf_run hk O st tr hG x] at he
  cases hr : RunS (gul := gul) (World.enter O st tr) u (jmp0 o) [singleReq o r x] with
  | none =>
    have := blur_isSome he
    rw [hr,hnom] at this; cases this
  | some z =>
    obtain ⟨z',hz',eq⟩ := ready.unary_run wu hs hp mid.ent O st tr hO.trace x hf hr
    rw [show (unaryArg o r).th.there = o by rfl] at hz'
    rw [hz',← eq,← hr]; exact he

theorem Generated.split_runs {cape : Cape} {dat : Noun} {nd d : Need} {imm : List (Nat × Noun)}
    {H : Comp.Gen TM} (h : Generated L j b false n t nx s) (hP : InvP (gul := gul) L)
    (hL : Valid L) (hm : Memo L j c) (w : WorkerWalk (env L j).need s nx)
    (ht : TreeEnts s.sofp nx.laz.ents) (hb : b.less = .mk cape dat) (hcn : capeNorm cape = true)
    (ha : needOrdAllocRegs t s.g = some (nd,G)) (hbake : bakeNeed nd b.less = some (d,imm))
    (hl : workerLazyS nd cape nx.th.there nx.laz {s with g := G} = some ((),u))
    (hs : softDone softEmit TreapMap.tap u = some H)
    (hop : addOps nx.th.there (loads imm) H = some ((),F)) :
    RunsBody j L b n F nx.th.there d gul ans := by
  obtain ⟨_,_,ha',ho,hnd,hr,hpn,_,ht'⟩ := allocRegs_ret t s.g (shape_complete h.complete)
  rw [ha] at ha'; cases ha'
  have hc : Complete (needToOrd nd) := ht'.symm ▸ h.complete
  have ready := w.splitReady ht (hL.stat j (sndOf (codeTabOf L.code).nomm)).nolax hc ho hr hl
  have mid := w.splitMid ht (h.cell w) h.post hc ho hnd hr hl ready
  have graph := h.graph (.split hb ha hbake hl)
  obtain ⟨_,he,mid',hp⟩ := graph.finishSoft ready mid
  rw [hs] at he; cases he
  have leaves := ready.leaves hs hp mid'
  have co := ready.coerceLaw (graph.term.loc.ltS graph.block)
    (w.coerceSim (gul := gul) ht hb ha hc hnd hl hcn)
  intro τ O st tr x fuel m hG hO hx hnom hf
  obtain ⟨new,mF,e,hk,hu,hfl,hg⟩ :=
    bake_fill nd b.less [] (d,imm) hbake hpn (alloc_noBNN _ _ _ _ ha) hnd x hx HoonMap.empty m hf
  have e' : new = imm := by simpa using e.symm
  subst new
  have hbk := bake_run leaves imm hk hu hop O st tr gul m mF hg
  obtain ⟨f,hf'⟩ := co (by rw [hs]; rfl) O st tr x mF hO.trace hx hfl
  have has : hasPartsOrd t x = true := by
    rw [← ht',← fits_ord,← fillNeed_isSome whole nd x HoonMap.empty,hfl]; rfl
  have hopen := h.enter hP hL hm O st tr x fuel f hG hO hx (fun _ => has) hnom
  rw [hbk,← run_closed O st mF tr u H (jmp0 nx.th.there) hs]
  cases hr : RunSpec.RunS (gul := gul) (World.enter O st tr) s nx.th (about x nx.th.there nx.laz f) with
  | none =>
    have := blur_isSome hopen
    rw [hr,hnom] at this; cases this
  | some z =>
    obtain ⟨z',hz',eq⟩ := hf' z hr
    rw [hz',← eq,← hr]; exact hopen

def Executes (j : JX FinMap Total.Regs) (L : LongB FinMap) (b : Bell) (n : Nomm)
    (y : Straight TM) (gul : Noun) (ans : CallAns) : Prop :=
  ∀ {τ : Type} (O : Oracle τ) (st : τ) (tr : Trace) (x : Noun) (fuel : Nat) (vs : List Noun),
    traceG tr → OracleAtA O ans gul (codeTabOf L.code).nomm (env L j) fuel 0 →
    SkaModel.Fits b.less x → (nommA libT gul ans fuel tr x n).isSome = true →
    split y.need x = some vs →
    RunSpec.blur ((execEntry libT O st y vs tr gul).map (·.1)) = RunSpec.blur (nommA libT gul ans fuel tr x n)

theorem RunsBody.executes {d : Need} {y : Straight TM}
    (h : RunsBody j L b n G o d gul ans) (law : StraightLaw G d o y) :
    Executes j L b n y gul ans := by
  intro τ O st tr x fuel vs hG hO hx hnom hvs
  rw [law.1] at hvs
  obtain ⟨m,hm⟩ := fill_of_split whole d x vs HoonMap.empty hvs
  rw [law.2 O st tr gul x vs m hvs hm]
  exact h O st tr x fuel m hG hO hx hnom hm

end
end Formalization.Link.Workers.Run
