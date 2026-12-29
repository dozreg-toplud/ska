import proofs.generated.ArmParts.EntryCut
import proofs.Link.Entries.RunFrame

namespace Formalization.Link.Entries.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Nary
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
theorem localSure_at (d : Noun) : slot? armtab.«s6/comp/$/local-sure».cax (C battery d) = some localSureArm := by
  have h : slot? armtab.«s6/comp/$/local-sure».bax battery = some localSureArm := by unfold localSureArm battery; kernel_rfl
  exact h

theorem localSure_gate (d : Noun) : nock d localSureArm = some (C localSureFol (C (plainBunt localSureArm) d)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt localSureArm battery
  kernel_rfl

attribute [local irreducible] trap simple runFol battery gate compileSccContext

variable (mode : Bool) (p q : Nomm) (goal : CGoalL LS) (region : List Nat)
  (lay : Lay) (ls b : Noun) (g : GenSf TM) (ca : Noun)
  (rin pu : Noun) (who : Bell) (key : Option Noun) (a : Sock)

def pickFrame :=
  C (A 1) (C rin (C pu (frame mode (.n2 p q (some (who,key,a))) goal region lay (door g ca ls b))))

def decision : Nary.Entry → Noun
  | .mono => C (A 0) NeedOrd.this.toNoun
  | .nary t => C (A 1) t.toNoun

theorem pick_key (x y : Noun) :
    nock (pickFrame mode p q goal region lay ls b g ca rin pu who (some (C x y)) a) pickBody =
      some (C (decision .mono) (state g ca)) := by
  simp [pickFrame,frame,door,pickBody,nock_exec,Nomm.toNoun,unitNoun,decision,NeedOrd.toNoun,Tag.this]

def plainKey (k : Option Noun) := k = Option.none ∨ ∃ n, k = some (A n)

theorem pick_flat {v : Lay} (hk : plainKey key) (hv : layOf p lay = some v)
    (h : ∀ l r, v ≠ Lay.cell l r) :
    nock (pickFrame mode p q goal region lay ls b g ca rin pu who key a) pickBody =
      some (C (decision .mono) (state g ca)) := by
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
    (hv : layOf p lay = some (.cell l r))
    (ht : returns shapeFol who.toNoun (door g ca ls b) (C t.toNoun (state g d)))
    (h : t = NeedOrd.this) :
    nock (pickFrame mode p q goal region lay ls b g ca rin pu who key a) pickBody =
      some (C (decision .mono) (state g d)) := by
  subst t
  have hl := lay_link g ca ls b hv
  unfold returns door at hl ht
  simp only [state,genSfNoun,genNoun,softFrame,pay,NeedOrd.toNoun] at hl ht
  rcases hk with rfl | ⟨k,rfl⟩ <;>
    simp [pickFrame,frame,door,pickBody,nock_exec,Nomm.toNoun,unitNoun,decision,NeedOrd.toNoun,
      Tag.this,lay_at,lay_gate,hl,layNoun,shape_at,shape_gate,ht,state,genSfNoun,genNoun,softFrame,pay]

variable {l r : Lay} {u w t sur : NeedOrd} {d e : Noun}

theorem pick_pair (hk : plainKey key) (hv : layOf p lay = some (.cell l r))
    (ht : returns shapeFol who.toNoun (door g ca ls b) (C (NeedOrd.pair u w).toNoun (state g d)))
    (hb : bakeNeedOrd (.pair u w) who.less = some t)
    (hf : layFits (.cell l r) (.pair u w) = true) :
    nock (pickFrame mode p q goal region lay ls b g ca rin pu who key a) pickBody =
      some (C (decision (.nary t)) (state g d)) := by
  have hl := lay_link g ca ls b hv
  have ho := ord_link hb
  have hj := layFits_link (.cell l r) (.pair u w)
  rw [hf] at hj
  unfold returns at hl ht ho hj
  simp only [door,state,genSfNoun,genNoun,softFrame,pay,NeedOrd.toNoun,Bell.toNoun,layNoun,flag] at hl ht ho hj
  rcases hk with rfl | ⟨k,rfl⟩ <;>
    simp [pickFrame,frame,door,pickBody,nock_exec,Nomm.toNoun,unitNoun,decision,
      lay_at,lay_gate,hl,shape_at,shape_gate,ht,state,genSfNoun,genNoun,softFrame,pay,
      Bell.toNoun,ord_at,ord_gate,ho,layFits_at,layFits_gate,hj]

theorem pick_partial (hk : plainKey key) (hv : layOf p lay = some (.cell l r))
    (ht : returns shapeFol who.toNoun (door g ca ls b) (C (NeedOrd.pair u w).toNoun (state g d)))
    (hb : bakeNeedOrd (.pair u w) who.less = some t)
    (hf : layFits (.cell l r) (.pair u w) = false)
    (hr : returns localSureFol who.toNoun (door g d ls b) (C sur.toNoun (state g e)))
    {ok : Bool} (h : layFitsLocal (.cell l r) (.pair u w) sur who.less = some ok) :
    nock (pickFrame mode p q goal region lay ls b g ca rin pu who key a) pickBody =
      some (C (decision (if ok then .nary t else .mono)) (state g e)) := by
  have hl := lay_link g ca ls b hv
  have ho := ord_link hb
  have hj := layFits_link (.cell l r) (.pair u w)
  have hx := fits_link h
  rw [hf] at hj
  unfold returns at hl ht ho hj hr hx
  simp only [door,state,genSfNoun,genNoun,softFrame,pay,NeedOrd.toNoun,Bell.toNoun,layNoun] at hl ht ho hj hr hx
  rcases hk with rfl | ⟨k,rfl⟩ <;> cases ok <;>
    simp [pickFrame,frame,door,pickBody,nock_exec,Nomm.toNoun,unitNoun,decision,NeedOrd.toNoun,Tag.this,
      lay_at,lay_gate,hl,shape_at,shape_gate,ht,state,genSfNoun,genNoun,softFrame,pay,
      Bell.toNoun,ord_at,ord_gate,ho,layFits_at,layFits_gate,hj,localSure_at,localSure_gate,hr,
      localFit_at,localFit_gate,hx,flag]

end
end Formalization.Link.Entries.Run
