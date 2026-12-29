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

theorem run_eq : runFol =
    C (A 8) (C (C (A 1) (C simple trap)) (C (A 9) (C (A 5) (C (A 0) (A 1))))) := by
  unfold runFol fastBody runArm battery simple trap
  kernel_rfl

theorem start_run (mode : Bool) (n : Nomm) (t : NeedOrd) (ctx out : Noun)
    (h : nock (frame mode n .done [] (input mode t) ctx) trap = some out) :
    returns runFol (runSample mode n.toNoun t) ctx out := by
  unfold returns
  conv => lhs; arg 2; rw [run_eq]
  simp only [nock_exec]
  exact h

def tagTest (op : Noun) (yes no : Noun) :=
  C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 58))) (C op (C (A 1) (A 1))))) (C yes no))
def tagged (n : Nat) := C (A 5) (C (C (A 1) (A n)) (C (A 0) (A 116)))
def branch (i : Nat) := (slot? i trap).getD (A 0)
def case7 : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 5) (C (A 10) (C (C (A 239) (C (A 8) (C (C (A 9) (C (A 191222) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 490)) (C (A 0) (A 495)))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 58) (C (A 0) (A 235))) (C (A 0) (A 1)))))))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 9) (C (A 5) (C (A 10) (C (C (A 118) (C (A 0) (A 2))) (C (A 10) (C (C (A 58) (C (A 0) (A 490))) (C (A 0) (A 3))))))))))))))))

theorem dispatch : trap =
    tagTest (C (A 3) (C (A 0) (A 116))) (branch 14) (
    tagTest (tagged 0) (branch 126) (
    tagTest (tagged 1) (branch 1022) (
    tagTest (tagged 2) (branch 8190) (
    tagTest (tagged 3) (branch 65534) (
    tagTest (tagged 4) (branch 524286) (
    tagTest (tagged 5) (branch 4194302) (
    tagTest (tagged 6) (branch 33554430) (
    tagTest (tagged 7) case7 (
    branch 268435455))))))))) := by
  unfold tagTest tagged branch trap case7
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
  simp [tagTest,tagged,case7,Nomm.toNoun,nock_exec,lay_at,lay_gate,hl,hq,hp]

end
end Formalization.Link.Workers.Run
