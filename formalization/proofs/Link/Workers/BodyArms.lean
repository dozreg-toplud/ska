import proofs.generated.Link.WorkerPlan.SecondFact
import proofs.Link.Workers.Lazy
import proofs.Link.Analysis.RoadPure

namespace Formalization.Link.Workers.Body
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open SkaModel.Worker Coerce
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

def initial : Noun :=
  (C (A 0) (C (A 1) (C (A 0) (C (A 7239026) (C (A 0) (C (A 0) (C (A 0) (C (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))) (C (A 0) (C (A 0) (A 0)))))))))))

def monoEnd : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 126)) (C (A 9) (C (A 3059572) (C (A 10) (C (C (A 6) (C (A 0) (A 62))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 5628) (C (A 10) (C (C (A 6) (C (A 0) (A 126))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (C (A 8) (C (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 764894) (C (A 10) (C (C (A 6) (C (A 0) (A 126))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 1954047342)) (C (C (C (C (C (A 1) (A 1936287860)) (C (A 0) (A 5))) (C (A 1) (A 0))) (C (A 1) (A 0))) (C (C (A 1) (A 0)) (C (A 0) (A 4)))))))) (C (A 0) (A 2)))))))) (C (A 0) (A 16126)))))))))))))

def splitEnd : Noun :=
  (C (A 6) (C (C (A 3) (C (A 0) (A 4088))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 22)))) (C (C (A 8) (C (C (A 0) (A 23)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 254)) (C (A 9) (C (A 24054) (C (A 10) (C (C (A 6) (C (A 0) (A 126))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 62))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 48826) (C (A 0) (A 4095)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 32760)))) (C (A 0) (A 2)))))))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 8) (C (C (A 8) (C (C (A 0) (A 1022)) (C (A 9) (C (A 24060) (C (A 10) (C (C (A 6) (C (A 0) (A 510))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (C (A 0) (A 30)) (C (C (A 0) (A 250)) (C (A 0) (A 131056)))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 8) (C (C (A 0) (A 1022)) (C (A 9) (C (A 5628) (C (A 10) (C (C (A 6) (C (A 0) (A 510))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 8) (C (C (A 8) (C (C (A 0) (A 1022)) (C (A 9) (C (A 95615) (C (A 10) (C (C (A 6) (C (A 0) (A 510))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 30)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 268435455)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 13)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (C (A 1) (A 7171433)) (C (C (A 0) (A 13)) (C (A 0) (A 12))))) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (C (A 8) (C (C (A 8) (C (C (A 0) (A 1022)) (C (A 9) (C (A 764894) (C (A 10) (C (C (A 6) (C (A 0) (A 510))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 1954047342)) (C (C (C (C (A 0) (A 4)) (C (A 1) (A 0))) (C (A 1) (A 0))) (C (C (A 1) (A 0)) (C (A 0) (A 14)))))))) (C (A 0) (A 2)))))))) (C (A 0) (A 65278))))))))))))))))))))) (C (A 0) (A 0))))) (C (A 0) (A 0)))))

def finishBody : Noun :=
  (C (A 6) (C (C (A 0) (A 16367)) (C monoEnd splitEnd)))

def genBody : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 348) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 122)) (C (C (A 0) (A 246)) (C (A 0) (A 60))))) (C (A 0) (A 2)))))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 1526) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (C (A 0) (A 250)) (C (C (A 0) (A 502)) (C (A 0) (A 1006)))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 1006) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 1) initial) (C (A 7) (C (C (A 10) (C (C (A 766) (C (A 0) (A 2030))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 46) (C (A 1) (A 7239026))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 14)) (C (A 9) (C (A 47870) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 508))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 6) (C (C (A 0) (A 4079)) (C (C (A 1) (A 119)) (C (A 8) (C (C (A 9) (C (A 1398) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2))))))))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 62)) (C (A 9) (C (A 12287) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 16367)) (C (C (A 0) (A 62)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1701736292) (A 0))))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 6))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 30) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) finishBody))))))))))))))))))))))))))))))))))

def outer : Noun :=
  (C (A 8) (C (C (A 0) (A 2046)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) genBody) (C (A 0) (A 1)))))) (C (A 0) (A 2))))))))

theorem compile_body : compileFol = outer := by
  unfold compileFol plainBody compileArm outer genBody finishBody monoEnd splitEnd initial
  kernel_rfl

theorem road_at : slot? 510 compileSccContext = some (C rpBat (C rpSam rpCtx)) := by kernel_rfl

attribute [local irreducible] compileSccContext
theorem compile_run (sam y : Noun)
    (h : nock (C genBody (C compileFol (C sam compileSccContext))) genBody = some y) :
    returns compileFol sam compileSccContext y := by
  let T := C genBody (C compileFol (C sam compileSccContext))
  have ht : nock T rpK = some y := by
    simp only [T,rpK,nock_exec,h]
  have hr : nock (C rpBat (C T rpCtx)) rpBat = some y := by
    rw [rp_run_iff T rpCtx rpL5 y rp_layer4 rp_l5 rp_mean_at]
    obtain ⟨n,hm⟩ := mink_of_evalH rpLib (A 0) (SkaModel.Eval.toEvalH (eval_of_nock ht))
    exact ⟨⟨y,n,hm []⟩,ht⟩
  unfold returns
  conv => lhs; arg 2; rw [compile_body]; unfold outer
  unfold T at hr
  simp [nock_exec,road_at,hr]
-- Compiler gates

def compilerArm := (slot? 348 compileSccContext).getD (A 0)
theorem compiler_at : slot? 348 compileSccContext = some compilerArm := by
  unfold compilerArm compileSccContext; kernel_rfl
theorem compiler_gate : nock compileSccContext compilerArm = some (C gate (C (plainBunt compilerArm) compileSccContext)) := by
  have ha : PlainArm compilerArm := by
    unfold PlainArm plainBunt plainBody compilerArm compileSccContext
    kernel_rfl
  have he : plainBody compilerArm = gate := by unfold compilerArm compileSccContext plainBody gate; kernel_rfl
  rw [plainArm_nock ha,he]

def inlArm := (slot? 1526 compileSccContext).getD (A 0)
theorem inl_at : slot? 1526 compileSccContext = some inlArm := by
  unfold inlArm compileSccContext; kernel_rfl
def inlFol := fastBody inlArm
theorem inl_gate : nock compileSccContext inlArm = some (C inlFol (C (fastBunt inlArm) compileSccContext)) := by
  have ha : FastArm inlArm := by
    unfold FastArm fastBunt fastBody inlArm compileSccContext
    kernel_rfl
  exact fastArm_nock ha _

def bakeArm := (slot? 48826 compileSccContext).getD (A 0)
theorem bake_at : slot? 48826 compileSccContext = some bakeArm := by
  unfold bakeArm compileSccContext; kernel_rfl
def bakeFol := fastBody bakeArm
theorem bake_gate : nock compileSccContext bakeArm = some (C bakeFol (C (fastBunt bakeArm) compileSccContext)) := by
  have ha : FastArm bakeArm := by
    unfold FastArm fastBunt fastBody bakeArm compileSccContext
    kernel_rfl
  exact fastArm_nock ha _

def layoutArm := (slot? 1398 compileSccContext).getD (A 0)
theorem layout_at : slot? 1398 compileSccContext = some layoutArm := by
  unfold layoutArm compileSccContext; kernel_rfl
def layoutFol := plainBody layoutArm
theorem layout_gate : nock compileSccContext layoutArm = some (C layoutFol (C (plainBunt layoutArm) compileSccContext)) := by
  have ha : PlainArm layoutArm := by
    unfold PlainArm plainBunt plainBody layoutArm compileSccContext
    kernel_rfl
  exact plainArm_nock ha _

def toStraightArm := (slot? 502750 battery).getD (A 0)
theorem toStraight_at (d : Noun) : slot? 764894 (C battery d) = some toStraightArm := by
  have h : slot? 502750 battery = some toStraightArm := by unfold toStraightArm battery; kernel_rfl
  rw [← h]; simp [slot?,axisPath,axisPathFuel,slotAtPath]
def toStraightFol := fastBody toStraightArm
theorem toStraight_gate (d : Noun) : nock d toStraightArm = some (C toStraightFol (C (fastBunt toStraightArm) d)) := by
  have ha : FastArm toStraightArm := by
    unfold FastArm fastBunt fastBody toStraightArm battery
    kernel_rfl
  exact fastArm_nock ha _

def kerfArm := (slot? 2010996 battery).getD (A 0)
theorem kerf_at (d : Noun) : slot? 3059572 (C battery d) = some kerfArm := by
  have h : slot? 2010996 battery = some kerfArm := by unfold kerfArm battery; kernel_rfl
  rw [← h]; simp [slot?,axisPath,axisPathFuel,slotAtPath]
def kerfFol := fastBody kerfArm
theorem kerf_gate (d : Noun) : nock d kerfArm = some (C kerfFol (C (fastBunt kerfArm) d)) := by
  have ha : FastArm kerfArm := by
    unfold FastArm fastBunt fastBody kerfArm battery
    kernel_rfl
  exact fastArm_nock ha _

def planArm := (slot? 31486 battery).getD (A 0)
theorem plan_at (d : Noun) : slot? 47870 (C battery d) = some planArm := by
  have h : slot? 31486 battery = some planArm := by unfold planArm battery; kernel_rfl
  rw [← h]; simp [slot?,axisPath,axisPathFuel,slotAtPath]
def planFol := plainBody planArm
theorem plan_gate (d : Noun) : nock d planArm = some (C planFol (C (plainBunt planArm) d)) := by
  have ha : PlainArm planArm := by
    unfold PlainArm plainBunt plainBody planArm battery
    kernel_rfl
  exact plainArm_nock ha _

def doneArm := (slot? 3580 battery).getD (A 0)
theorem done_at (d : Noun) : slot? 5628 (C battery d) = some doneArm := by
  have h : slot? 3580 battery = some doneArm := by unfold doneArm battery; kernel_rfl
  rw [← h]; simp [slot?,axisPath,axisPathFuel,slotAtPath]

def runArm := (slot? 8191 battery).getD (A 0)
theorem run_at (d : Noun) : slot? 12287 (C battery d) = some runArm := by
  have h : slot? 8191 battery = some runArm := by unfold runArm battery; kernel_rfl
  rw [← h]; simp [slot?,axisPath,axisPathFuel,slotAtPath]
def runFol := fastBody runArm
theorem run_gate (d : Noun) : nock d runArm = some (C runFol (C (fastBunt runArm) d)) := by
  have ha : FastArm runArm := by
    unfold FastArm fastBunt fastBody runArm battery
    kernel_rfl
  exact fastArm_nock ha _

def allocArm := (slot? 15862 battery).getD (A 0)
theorem alloc_at (d : Noun) : slot? 24054 (C battery d) = some allocArm := by
  have h : slot? 15862 battery = some allocArm := by unfold allocArm battery; kernel_rfl
  rw [← h]; simp [slot?,axisPath,axisPathFuel,slotAtPath]
def allocFol := fastBody allocArm
theorem alloc_gate (d : Noun) : nock d allocArm = some (C allocFol (C (fastBunt allocArm) d)) := by
  have ha : FastArm allocArm := by
    unfold FastArm fastBunt fastBody allocArm battery
    kernel_rfl
  exact fastArm_nock ha _

theorem make (ls b : Noun) :
    returns gate (C ls (C (A 0) b)) compileSccContext (C battery (C initial (pay ls b))) := by
  have he : gate = C (A 8) (C (C (A 1) initial) (C (C (A 1) battery) (C (A 0) (A 1)))) := by
    unfold gate plainBody initial battery
    kernel_rfl
  unfold returns pay
  conv => lhs; arg 2; rw [he]
  simp [nock_exec]

theorem layout (n : NeedOrd) :
    returns layoutFol n.toNoun compileSccContext (layNoun (workerLay n)) := by
  have he : layoutFol = Gen.WorkerPlan.formula13 := by
    unfold layoutFol plainBody layoutArm compileSccContext
    kernel_rfl
  have hf : fits Gen.WorkerPlan.store Gen.WorkerPlan.worker_lay_context compileSccContext := by
    unfold compileSccContext
    prove_fits
  rw [he]
  exact nock_of_minkR (Gen.WorkerPlan.«s6/worker-lay».link libP hf n (A 0) [])

def start : GenSf TM := GenSf.ofGen gen0

theorem start_state (ca : Noun) :
    state start ca = C (A 0) (C (A 1) (C (A 0) (C (A 7239026) (C (A 0)
      (C (A 0) (C (A 0) (C ca (C (A 0) (C (A 0) (A 0)))))))))) := by
  simp only [state,start,genSfNoun,softFrame,genNoun,GenSf.ofGen,gen0,HoonMap.toNoun_empty]
  rfl

attribute [local irreducible] battery gate

def sam (ls b ca : Noun) (m : Bool) := C b (C ls (C (A 0) (C ca (flag m))))

def buildFrame (ls b ca : Noun) (m : Bool) :=
  C genBody (C compileFol (C (sam ls b ca m) compileSccContext))

def input (m : Bool) (t : NeedOrd) := bif m then Lay.w else workerLay t

def runSample (m : Bool) (n : Noun) (t : NeedOrd) :=
  C (flag m) (C n (C (C (A 1701736292) (A 0)) (C (A 0) (layNoun (input m t)))))

def finishFrame (ls b ca n : Noun) (m : Bool) (t : NeedOrd) (nex gen : Noun) :=
  C nex (C (layNoun (input m t)) (C t.toNoun (C gen (C n
    (C (C battery (C initial (pay ls b))) (buildFrame ls b ca m))))))

theorem begin_run (ls b c c₁ c₂ n : Noun) (m : Bool) (t : NeedOrd) (nex gen : Noun)
    (hi : returns inlFol (C b (C ls (C (A 0) c))) compileSccContext (C n c₁))
    (hp : returns planFol b (door start c₁ ls b) (C t.toNoun (state start c₂)))
    (hr : returns runFol (runSample m n t) (door start c₂ ls b) (C nex gen)) :
    nock (buildFrame ls b c m) genBody =
      nock (finishFrame ls b c₁ n m t nex gen) finishBody := by
  have hm := make ls b
  have hl := layout t
  unfold returns at hi hp hr hm hl
  simp only [door,start_state,runSample] at hp hr
  unfold finishFrame buildFrame sam
  conv => lhs; arg 2; unfold genBody
  cases m <;> simp [input,flag,layNoun] at hr <;>
    simp [input,flag,layNoun,nock_exec,compiler_at,compiler_gate,hm,inl_at,inl_gate,hi,initial,
    plan_at,plan_gate,hp,layout_at,layout_gate,hl,run_at,run_gate,hr]

def entry (nd : Need) (o : Nat) :=
  C (A 1954047342) (C (C (C (needNoun nd) (A 0)) (A 0)) (C (A 0) (A o)))

theorem mono (ls b ca n : Noun) (t : NeedOrd) (nex gen gen₁ : Noun) (o r : Nat)
    (g : GenSf TM) (out result : Noun)
    (hk : returns kerfFol nex (C battery (C gen (pay ls b))) (C (C (A o) (A r)) gen₁))
    (hd : nock (C battery (C gen₁ (pay ls b))) doneArm = some (state g out))
    (ht : returns toStraightFol (entry (.this r) o) (door g out ls b) result) :
    nock (finishFrame ls b ca n true t nex gen) finishBody = some (C result out) := by
  unfold returns at hk ht
  unfold entry door at ht
  simp only [state,genSfNoun,genNoun,softFrame,needNoun,Tag.this] at ht hd
  simp [finishFrame,buildFrame,sam,flag,finishBody,monoEnd,nock_exec,kerf_at,kerf_gate,hk,
    done_at,hd,toStraight_at,toStraight_gate,ht]

def immN (imm : List (Nat × Noun)) := listNoun (fun x => C (A x.1) x.2) imm
def loads (imm : List (Nat × Noun)) := imm.map fun x => Pole.imm x.2 x.1

theorem turn_loads (imm : List (Nat × Noun)) (bc : Noun) :
    nock (C turn.battery (C (C (immN imm)
      (C (C (C (A 1) (A 7171433)) (C (C (A 0) (A 13)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) bc))) layer2))
      turn.battery = some (listNoun Pole.toNoun (loads imm)) := by
  have h := nock_of_minkR (turn_link libP (fun x : Nat × Noun => C (A x.1) x.2)
      (fun x : Nat × Noun => C (A 7171433) (C x.2 (A x.1))) imm
      (C (C (A 1) (A 7171433)) (C (C (A 0) (A 13)) (C (A 0) (A 12))))
      (C (A 0) (A 0)) bc (A 0) [] (fun x _ => by simp [nock_exec]))
  rw [loads,listNoun_listN,List.map_map,← listNoun_listN]
  exact h

theorem layer_at : slot? 65535 compileSccContext = some layer2 := by kernel_rfl

theorem split (ls ca n : Noun) (b : Bell) (cape : Cape) (dat : Noun)
    (hb : b.less = .mk cape dat) (t : NeedOrd) (laz : Lazy Gen.CoerceLazy.S)
    (o : Nat) (gen : Noun) (ned baked : Need) (imm : List (Nat × Noun))
    (c : Noun) (g g' s : GenSf TM) (G : Comp.Gen TM) (result : Noun)
    (ha : returns allocFol t.toNoun (C battery (C gen (pay ls b.toNoun)))
      (C (needNoun ned) (state g c)))
    (hbake : returns bakeFol (C (needNoun ned) b.less.toNoun) compileSccContext
      (C (needNoun baked) (immN imm)))
    (hd : g.g.drop = false)
    (hl : workerLazyS ned cape o laz g = some ((),g'))
    (hs : nock (door g' c ls b.toNoun) doneArm = some (state s c))
    (hm : s.g.drop = false)
    (hop : addOps o (loads imm) s.g = some ((),G))
    (ht : returns toStraightFol (entry baked o) (door {s with g := G} c ls b.toNoun) result) :
    nock (finishFrame ls b.toNoun ca n false t (nextNoun ⟨laz,jmp0 o⟩) gen) finishBody =
      some (C result c) := by
  have hz := lazy_run c ls b.toNoun hd hl
  have hload := add_run c ls b.toNoun hm hop
  unfold returns at ha hbake hz hload ht
  simp only [entry,door,Bell.toNoun,hb,Sock.toNoun,state,genSfNoun,softFrame,genNoun] at ha hbake hz hs hload ht
  simp [finishFrame,buildFrame,sam,flag,finishBody,splitEnd,Bell.toNoun,hb,Sock.toNoun,
    nextNoun,jmp0,Jmp.toNoun,listNoun,nock_exec,alloc_at,alloc_gate,ha,bake_at,bake_gate,hbake,
    lazy_at,lazy_gate,hz,done_at,hs,layer_at,turn.arm_at,turn_arm,turn_loads,
    add_at,Coerce.add_gate,hload,toStraight_at,toStraight_gate,ht]

end
end Formalization.Link.Workers.Body
