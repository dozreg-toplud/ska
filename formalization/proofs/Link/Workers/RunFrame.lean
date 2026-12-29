import proofs.generated.ArmParts.WorkerCut
import proofs.Link.Molds.Goal
import proofs.Link.Workers.Select
import proofs.generated.Link.RunTrap.FirstFact

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

def simple := Gen.RunTrap.formula53
def trap := Gen.RunTrap.formula82

def frame (mode : Bool) (n : Nomm) (goal : CGoalL LS) (region : List Nat) (offer : Lay) (ctx : Noun) :=
  C (C simple trap) (C runFol
    (C (C (flag mode) (C n.toNoun (C (goalNoun goal) (C (listNoun A region) (layNoun offer))))) ctx))

theorem run_eq : runFol = runBody simple trap := by
  unfold runFol fastBody runArm battery runBody simple trap
  kernel_rfl

theorem start_run (mode : Bool) (n : Nomm) (t : NeedOrd) (ctx out : Noun)
    (h : nock (frame mode n .done [] (input mode t) ctx) trap = some out) :
    returns runFol (runSample mode n.toNoun t) ctx out := by
  unfold returns
  conv => lhs; arg 2; rw [run_eq]
  simp only [runBody,nock_exec]
  exact h

def case2 := (slot? case2Axis trap).getD (A 0)
def direct := (slot? directAxis trap).getD (A 0)

theorem dispatch : trap = dispatchBody case2 := by
  unfold dispatchBody case2 trap
  kernel_rfl

attribute [local irreducible] trap simple runFol battery gate compileSccContext
variable (mode : Bool) (p q : Nomm) (goal : CGoalL LS) (region : List Nat)
  (offer : Lay) (ls b : Noun) (g : GenSf TM) (ca : Noun)

theorem compose {v : Lay} {nex : NextL LS} {d out : Noun}
    (hv : layOf p offer = some v)
    (hq : nock (frame mode q goal region v (door g ca ls b)) trap = some (C (nextNoun nex) d))
    (hp : nock (frame mode p nex.goal region offer (C battery (C d (pay ls b)))) trap = some out) :
    nock (frame mode (.n7 p q) goal region offer (door g ca ls b)) trap = some out := by
  have hl := lay_link g ca ls b hv
  unfold returns at hl
  conv => lhs; arg 2; rw [dispatch]
  simp only [frame,door,NextL.goal,goalNoun,nextNoun] at hl hq hp ⊢
  simp [dispatchBody,case7,Nomm.toNoun,nock_exec,lay_at,lay_gate,hl,hq,hp]

end
end Formalization.Link.Workers.Run
