import proofs.generated.ArmParts.EntryCut
import proofs.Link.Entries.Emit

namespace Formalization.Link.Entries.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Nary
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
def pes (z : Nary.Entry) (vs : List Nat) : Option Nat :=
  match z with
  | .mono => some (vs.headD 0)
  | .nary _ => Option.none

def HasHead (z : Nary.Entry) (k : Option Noun) (vs : List Nat) :=
  vs = [] → z ≠ .mono ∧ plainKey k

variable (mode : Bool) (p q : Nomm) (goal : CGoalL LS) (region : List Nat) (lay : Lay)
  (ctx pu : Noun) (who : Bell) (key : Option Noun) (a : Sock)
  (rin : Option Ring) (z : Nary.Entry) (sf sur nd : Noun) (vs : List Nat)

def opFrame :=
  C sf (C sur (C (listNoun A vs) (C nd (C (decision z) (C (A 1)
    (C (unitNoun Ring.toNoun rin) (C pu (frame mode (.n2 p q (some (who,key,a))) goal region lay ctx))))))))

theorem jump_op (cl : Noun) (h : HasHead z key vs) :
    nock (C mkJump (C (A 0) (C cl (opFrame mode p q goal region lay ctx pu who key a rin z sf sur nd vs))))
      mkJump = some (jumpOpR who rin (pes z vs) vs).toNoun := by
  cases z with
  | mono =>
    cases vs with
    | nil => exact False.elim ((h rfl).1 rfl)
    | cons x xs =>
      cases rin <;> simp [mkJump,opFrame,frame,Nomm.toNoun,decision,unitNoun,listNoun,nock_exec,
        jumpOpR,pes,Termin.toNoun,Tag.jsp,Tag.jsf]
  | nary t =>
    cases rin <;> simp [mkJump,opFrame,frame,Nomm.toNoun,decision,unitNoun,nock_exec,
      jumpOpR,pes,Termin.toNoun,Tag.jmp,Tag.jmf]

theorem call_op (pro : Nat) (h : HasHead z key vs) :
    nock (C mkCall (C (C (A 0) (A pro)) (opFrame mode p q goal region lay ctx pu who key a rin z sf sur nd vs)))
      mkCall = some (callOpR who rin key (pes z vs) vs pro).toNoun := by
  cases z with
  | mono =>
    cases vs with
    | nil => exact False.elim ((h rfl).1 rfl)
    | cons x xs =>
      cases key with
      | none =>
        cases rin <;> simp [mkCall,opFrame,frame,Nomm.toNoun,decision,unitNoun,listNoun,nock_exec,
          callOpR,pes,Pole.toNoun,Tag.csl,Tag.csf]
      | some k =>
        simp [mkCall,opFrame,frame,Nomm.toNoun,decision,unitNoun,listNoun,nock_exec,
          callOpR,pes,Pole.toNoun,Tag.csm]
  | nary t =>
    cases key with
    | none =>
      cases rin <;> simp [mkCall,opFrame,frame,Nomm.toNoun,decision,unitNoun,nock_exec,
        callOpR,pes,Pole.toNoun,Tag.cal,Tag.caf]
    | some k =>
      cases k with
      | atom x =>
        simp [mkCall,opFrame,frame,Nomm.toNoun,decision,unitNoun,nock_exec,callOpR,pes,Pole.toNoun,Tag.cam]
      | cell x y =>
        cases vs with
        | nil =>
          have hk := (h rfl).2
          simp [plainKey] at hk
        | cons x xs =>
          simp [mkCall,opFrame,frame,Nomm.toNoun,decision,unitNoun,listNoun,nock_exec,
            callOpR,pes,Pole.toNoun,Tag.csm]

end
end Formalization.Link.Entries.Run
