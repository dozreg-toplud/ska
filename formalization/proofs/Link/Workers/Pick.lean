import proofs.Link.Workers.RunFrame

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
def pickBody : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 32446))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 64892)))) (C (C (A 3) (C (A 0) (A 64893))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (C (A 1) (C (A 0) (C (A 1936287860) (A 0)))) (C (A 0) (A 510))) (C (A 6) (C (C (A 0) (A 2)) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 12251118) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 32606))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 1) (A 1)) (C (A 0) (A 2))) (C (A 0) (A 1022))))))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 191222) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 4074)) (C (A 0) (A 4079)))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (C (A 1) (C (A 0) (C (A 1936287860) (A 0)))) (C (A 0) (A 1022))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 47870) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 65374))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 4))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (C (A 1) (C (A 0) (C (A 1936287860) (A 0)))) (C (A 0) (A 2046))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 5596) (C (A 0) (A 8191)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 261820)))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 1372) (C (A 0) (A 16383)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 30)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) (C (C (C (C (A 1) (A 1)) (C (A 0) (A 2))) (C (A 0) (A 4094))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 764892) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 261982))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 8190) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 382) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 62)) (C (C (A 0) (A 30)) (C (C (A 0) (A 6)) (C (A 0) (A 1048252)))))) (C (A 0) (A 2)))))))) (C (C (C (C (A 1) (A 1)) (C (A 0) (A 6))) (C (A 0) (A 8190))) (C (C (A 1) (C (A 0) (C (A 1936287860) (A 0)))) (C (A 0) (A 8190)))))))))))))))))))))))))))))))))))))))))))

def direct := (slot? 15 (branch 8190)).getD (A 0)
theorem pick_eq : (slot? 6 ((slot? 262143 direct).getD (A 0))) = some pickBody := by
  unfold direct branch trap pickBody
  kernel_rfl

theorem read_at (d : Noun) : slot? 764892 (C battery d) = some readArm := by
  have h : slot? 502748 battery = some readArm := by unfold readArm battery; kernel_rfl
  rw [← h]; simp [slot?,axisPath,axisPathFuel,slotAtPath]

theorem read_gate (d : Noun) : nock d readArm = some (C readFol (C (plainBunt readArm) d)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt readArm battery
  kernel_rfl

attribute [local irreducible] trap simple runFol battery gate compileSccContext

variable (mode : Bool) (p q : Nomm) (goal : CGoalL LS) (region : List Nat)
  (offer : Lay) (ls b : Noun) (g : GenSf TM) (ca : Noun)
  (rin pu : Noun) (who : Bell) (key : Option Noun) (a : Sock)

def pickFrame :=
  C (A 1) (C rin (C pu (frame mode (.n2 p q (some (who,key,a))) goal region offer (door g ca ls b))))

def decision : Worker.Entry → Noun
  | .whole => C (A 0) NeedOrd.this.toNoun
  | .split t => C (A 1) t.toNoun

theorem pick_key (x y : Noun) :
    nock (pickFrame mode p q goal region offer ls b g ca rin pu who (some (C x y)) a) pickBody =
      some (C (decision .whole) (state g ca)) := by
  simp [pickFrame,frame,door,pickBody,nock_exec,Nomm.toNoun,unitNoun,decision,NeedOrd.toNoun,Tag.this]

def plainKey (k : Option Noun) := k = Option.none ∨ ∃ n, k = some (A n)

theorem pick_flat {v : Lay} (hk : plainKey key) (hv : layOf p offer = some v)
    (h : ∀ l r, v ≠ Lay.cell l r) :
    nock (pickFrame mode p q goal region offer ls b g ca rin pu who key a) pickBody =
      some (C (decision .whole) (state g ca)) := by
  have hl := lay_link g ca ls b hv
  unfold returns door at hl
  have ha : ∃ n, layNoun v = A n := by
    cases v <;> try exact ⟨_,rfl⟩
    exact False.elim (h _ _ rfl)
  obtain ⟨n,hn⟩ := ha
  rcases hk with rfl | ⟨k,rfl⟩ <;>
    simp [pickFrame,frame,door,pickBody,nock_exec,Nomm.toNoun,unitNoun,decision,NeedOrd.toNoun,
      Tag.this,lay_at,lay_gate,hl,hn]

theorem pick_leaf {l r : Lay} {t : NeedOrd} {d : Noun} (hk : plainKey key)
    (hv : layOf p offer = some (.cell l r))
    (ht : returns planFol who.toNoun (door g ca ls b) (C t.toNoun (state g d)))
    (h : t = NeedOrd.this) :
    nock (pickFrame mode p q goal region offer ls b g ca rin pu who key a) pickBody =
      some (C (decision .whole) (state g d)) := by
  subst t
  have hl := lay_link g ca ls b hv
  unfold returns door at hl ht
  simp only [state,genSfNoun,genNoun,softFrame,pay,NeedOrd.toNoun] at hl ht
  rcases hk with rfl | ⟨k,rfl⟩ <;>
    simp [pickFrame,frame,door,pickBody,nock_exec,Nomm.toNoun,unitNoun,decision,NeedOrd.toNoun,
      Tag.this,lay_at,lay_gate,hl,layNoun,plan_at,plan_gate,ht,state,genSfNoun,genNoun,softFrame,pay]

variable {l r : Lay} {u w t sur : NeedOrd} {d e : Noun}

theorem pick_pair (hk : plainKey key) (hv : layOf p offer = some (.cell l r))
    (ht : returns planFol who.toNoun (door g ca ls b) (C (NeedOrd.pair u w).toNoun (state g d)))
    (hb : bakeNeedOrd (.pair u w) who.less = some t)
    (hf : offerFits (.cell l r) (.pair u w) = true) :
    nock (pickFrame mode p q goal region offer ls b g ca rin pu who key a) pickBody =
      some (C (decision (.split t)) (state g d)) := by
  have hl := lay_link g ca ls b hv
  have ho := ord_link hb
  have hj := offer_link (.cell l r) (.pair u w)
  rw [hf] at hj
  unfold returns at hl ht ho hj
  simp only [door,state,genSfNoun,genNoun,softFrame,pay,NeedOrd.toNoun,Bell.toNoun,layNoun,flag] at hl ht ho hj
  rcases hk with rfl | ⟨k,rfl⟩ <;>
    simp [pickFrame,frame,door,pickBody,nock_exec,Nomm.toNoun,unitNoun,decision,
      lay_at,lay_gate,hl,plan_at,plan_gate,ht,state,genSfNoun,genNoun,softFrame,pay,
      Bell.toNoun,ord_at,ord_gate,ho,offer_at,offer_gate,hj]

theorem pick_partial (hk : plainKey key) (hv : layOf p offer = some (.cell l r))
    (ht : returns planFol who.toNoun (door g ca ls b) (C (NeedOrd.pair u w).toNoun (state g d)))
    (hb : bakeNeedOrd (.pair u w) who.less = some t)
    (hf : offerFits (.cell l r) (.pair u w) = false)
    (hr : returns readFol who.toNoun (door g d ls b) (C sur.toNoun (state g e)))
    {ok : Bool} (h : fitsLocal (.cell l r) (.pair u w) sur who.less = some ok) :
    nock (pickFrame mode p q goal region offer ls b g ca rin pu who key a) pickBody =
      some (C (decision (if ok then .split t else .whole)) (state g e)) := by
  have hl := lay_link g ca ls b hv
  have ho := ord_link hb
  have hj := offer_link (.cell l r) (.pair u w)
  have hx := fits_link h
  rw [hf] at hj
  unfold returns at hl ht ho hj hr hx
  simp only [door,state,genSfNoun,genNoun,softFrame,pay,NeedOrd.toNoun,Bell.toNoun,layNoun] at hl ht ho hj hr hx
  rcases hk with rfl | ⟨k,rfl⟩ <;> cases ok <;>
    simp [pickFrame,frame,door,pickBody,nock_exec,Nomm.toNoun,unitNoun,decision,NeedOrd.toNoun,Tag.this,
      lay_at,lay_gate,hl,plan_at,plan_gate,ht,state,genSfNoun,genNoun,softFrame,pay,
      Bell.toNoun,ord_at,ord_gate,ho,offer_at,offer_gate,hj,read_at,read_gate,hr,
      localFit_at,localFit_gate,hx,flag]

end
end Formalization.Link.Workers.Run
