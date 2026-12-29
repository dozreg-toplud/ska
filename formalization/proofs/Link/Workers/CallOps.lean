import proofs.Link.Workers.Emit

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
def mkCall : Noun :=
  (C (A 7) (C (C (A 10) (C (C (A 12) (C (A 6) (C (C (A 0) (A 508)) (C (C (C (A 1) (A 0)) (C (A 0) (A 124))) (C (A 0) (A 12)))))) (C (A 0) (A 1)))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 4193982))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 1022)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (C (A 1) (A 7102819)) (C (C (A 0) (A 2096990)) (C (C (A 0) (A 62)) (C (A 0) (A 13))))) (C (C (A 1) (A 7107427)) (C (C (A 0) (A 2096990)) (C (C (A 0) (A 25)) (C (A 0) (A 13)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (C (A 1) (A 6709603)) (C (C (A 0) (A 2096990)) (C (C (A 0) (A 62)) (C (C (A 0) (A 13)) (C (A 0) (A 2045)))))) (C (C (A 1) (A 6714211)) (C (C (A 0) (A 2096990)) (C (C (A 0) (A 25)) (C (C (A 0) (A 13)) (C (A 0) (A 2045)))))))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 8387965))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (C (A 1) (A 7168355)) (C (C (A 0) (A 2096990)) (C (C (A 0) (A 62)) (C (C (A 0) (A 13)) (C (A 0) (A 8387965)))))) (C (C (A 1) (A 7172963)) (C (C (A 0) (A 2096990)) (C (C (A 0) (A 124)) (C (C (A 0) (A 13)) (C (A 0) (A 8387965))))))))) (C (C (A 1) (A 7172963)) (C (C (A 0) (A 2096990)) (C (C (A 0) (A 25)) (C (C (A 0) (A 13)) (C (A 0) (A 8387965))))))))))))))

def mkJump : Noun :=
  (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 6) (C (C (A 0) (A 1020)) (C (C (C (A 1) (A 0)) (C (A 0) (A 252))) (C (A 0) (A 6)))))) (C (A 0) (A 1)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2046)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (C (A 1) (A 7368042)) (C (C (A 0) (A 4194142)) (C (A 0) (A 126)))) (C (C (A 1) (A 7369578)) (C (C (A 0) (A 4194142)) (C (A 0) (A 13))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (C (A 1) (A 6712682)) (C (C (A 0) (A 4194142)) (C (C (A 0) (A 126)) (C (A 0) (A 4093))))) (C (C (A 1) (A 6714218)) (C (C (A 0) (A 4194142)) (C (C (A 0) (A 13)) (C (A 0) (A 4093)))))))))))))

def hotJump := (slot? 14 ((slot? 14 ((slot? 127 blocksBody).getD (A 0))).getD (A 0))).getD (A 0)
def hotCall := (slot? 14 ((slot? 131071 ((slot? 15 ((slot? 127 blocksBody).getD (A 0))).getD (A 0))).getD (A 0))).getD (A 0)

def doJump : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 682) (C (A 0) (A 16383)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0))))) (C (A 0) (A 2))))))))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 131070) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 10) (C (C (A 131070) (C (A 6) (C (C (A 0) (A 30)) (C (C (A 8) (C (C (A 9) (C (A 1534) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1818845556)))) (C (C (A 0) (A 8388446)) (C (C (A 0) (A 4094)) (C (C (A 0) (A 510)) (C (C (A 0) (A 126)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))))))))))))) (C (A 0) (A 2)))))))) (C (A 0) (A 131070)))))) (C (A 0) (A 1)))) (C (C (A 0) (A 2)) (C (A 0) (A 131070)))))))))))))

def doCall : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 682) (C (A 0) (A 65535)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 8) (C (C (A 0) (A 30)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 13)))) (C (A 0) (A 2)))))))) (C (A 1) (A 0))))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 7368552)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 12))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 524286) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 10) (C (C (A 524286) (C (A 6) (C (C (A 0) (A 126)) (C (C (A 8) (C (C (A 9) (C (A 1534) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1819042147)))) (C (C (A 0) (A 33554270)) (C (C (A 0) (A 16382)) (C (C (A 0) (A 2046)) (C (C (A 0) (A 510)) (C (C (A 0) (A 29)) (C (C (A 0) (A 28)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 67108542)))))))))))) (C (A 0) (A 2)))))))) (C (A 0) (A 524286)))))) (C (A 0) (A 1)))) (C (C (A 0) (A 2)) (C (A 0) (A 524286)))))))))))))

theorem blocks_eq : blocksBody =
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) mkCall) (C (A 0) (A 1))))) (C (A 8) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) mkJump) (C (A 0) (A 1))))) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4193982)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736292)) (C (A 0) (A 262124)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 6) (C (C (A 0) (A 32764)) (C (C (A 6) (C (C (A 0) (A 510)) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C hotJump doJump))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 4) (C (A 0) (A 2047)))))) (C (A 7) (C (C (A 10) (C (C (A 131070) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 3059572) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 262142) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 6) (C (C (A 0) (A 131068)) (C (C (A 6) (C (C (A 0) (A 2046)) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C hotCall doCall)))))))))))))))))))))))))))) := by
  unfold hotJump hotCall blocksBody direct branch trap doCall doJump mkCall mkJump
  kernel_rfl

def pes (z : Worker.Entry) (vs : List Nat) : Option Nat :=
  match z with
  | .whole => some (vs.headD 0)
  | .split _ => Option.none

def HasHead (z : Worker.Entry) (k : Option Noun) (vs : List Nat) :=
  vs = [] → z ≠ .whole ∧ plainKey k

variable (mode : Bool) (p q : Nomm) (goal : CGoalL LS) (region : List Nat) (offer : Lay)
  (ctx pu : Noun) (who : Bell) (key : Option Noun) (a : Sock)
  (rin : Option Ring) (z : Worker.Entry) (sf sur nd : Noun) (vs : List Nat)

def opFrame :=
  C sf (C sur (C (listNoun A vs) (C nd (C (decision z) (C (A 1)
    (C (unitNoun Ring.toNoun rin) (C pu (frame mode (.n2 p q (some (who,key,a))) goal region offer ctx))))))))

theorem jump_op (cl : Noun) (h : HasHead z key vs) :
    nock (C mkJump (C (A 0) (C cl (opFrame mode p q goal region offer ctx pu who key a rin z sf sur nd vs))))
      mkJump = some (jumpOpR who rin (pes z vs) vs).toNoun := by
  cases z with
  | whole =>
    cases vs with
    | nil => exact False.elim ((h rfl).1 rfl)
    | cons x xs =>
      cases rin <;> simp [mkJump,opFrame,frame,Nomm.toNoun,decision,unitNoun,listNoun,nock_exec,
        jumpOpR,pes,Termin.toNoun,Tag.jsp,Tag.jsf]
  | split t =>
    cases rin <;> simp [mkJump,opFrame,frame,Nomm.toNoun,decision,unitNoun,nock_exec,
      jumpOpR,pes,Termin.toNoun,Tag.jmp,Tag.jmf]


theorem call_op (pro : Nat) (h : HasHead z key vs) :
    nock (C mkCall (C (C (A 0) (A pro)) (opFrame mode p q goal region offer ctx pu who key a rin z sf sur nd vs)))
      mkCall = some (callOpR who rin key (pes z vs) vs pro).toNoun := by
  cases z with
  | whole =>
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
  | split t =>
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
end Formalization.Link.Workers.Run
