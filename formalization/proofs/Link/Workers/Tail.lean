import proofs.Link.Workers.Argument

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
attribute [local irreducible] trap simple runFol battery gate compileSccContext layer2 s7ctx ana
variable (mode : Bool) (p q : Nomm) (goal : CGoalL LS) (region : List Nat) (offer : Lay)
  (pu : Noun) (who : Bell) (key : Option Noun) (a : Sock)
  (rin : Option Ring) (z : Worker.Entry) (sf : Bool) (sur : NeedOrd) (n : Need)
  (ls b ca : Noun) {g u : GenSf TM} (o : Nat)

open Lazy

theorem tail_run {nx : NextL LS} (old : GenSf TM) {out : Noun} (hd : g.g.drop = false)
    (h : argStep n o region g = some (nx,u))
    (he : nock (C (nextNoun nx) (argFrame mode p q goal region offer pu who key a rin z sf sur n o
      (door u ca ls b))) endCode = some out) :
    nock (C (C (A o) (state g ca)) (active mode p q goal region offer pu who key a rin z sf sur n (door old ca ls b)))
      tailBody = some out := by
  have ha := arg_link mode p q goal region offer pu who key a rin z sf sur n ls b ca o hd h
  rw [tail_eq]
  simp only [argFrame,active,opFrame,frame,door] at ha he ⊢
  simp [tailCode,nock_exec,ha,he]

theorem bunt_eq : lazyNoun (ofSure Sure.bunt : Lazy LS) = C (C (C (A 1701736302) (A 0)) (A 0)) (A 0) := rfl

def formulaStep (mode : Bool) (q : Nomm) (th : Jmp) (region : List Nat) (offer : Lay)
    (ctx : Noun) (st : Noun) :=
  if safeFolFol q then some (C (nextNoun (⟨ofSure Sure.bunt,th⟩ : NextL LS)) st)
  else nock (frame mode q (.next (ofSure Sure.bunt) th) region offer ctx) trap

variable {L : LongB FinMap} (j : JX FinMap Total.Regs) (pend : Noun)
    {arg fol past sub : NextL LS} {v : GenSf TM} {G : Comp.Gen TM}
    {d e out : Noun}

theorem end_run
    (hq : formulaStep mode q arg.th region offer (door g ca (args L j pend) b) (state g ca) =
      some (C (nextNoun fol) (state u d)))
    (hu : u.g.drop = false)
    (ht : pastL (codeTabOf L.code).pure fol p region u.g = some (past,G))
    (hp : nock (frame mode p (.next arg.laz past.th) region offer (door {u with g := G} d (args L j pend) b))
      trap = some (C (nextNoun sub) (state v e)))
    (hc : returns copyFol (C (nextNoun sub) (lazyNoun past.laz)) (door v e (args L j pend) b) out) :
    nock (C (nextNoun arg) (argFrame mode p q goal region offer pu who key a rin z sf sur n o
      (door g ca (args L j pend) b))) endCode = some out := by
  have hs := safe_link q
  have ht' := past_link b d j pend (g := u) hu ht
  simp only [returns,formulaStep,argFrame,active,opFrame,frame,door,pay,Nomm.toNoun,nextNoun,
    goalNoun,Tag.next,bunt_eq] at hs ht' hq hp hc ⊢
  cases hsafe : safeFolFol q <;> simp only [hsafe,flag,Bool.false_eq_true,ite_false,ite_true] at hs hq hp ⊢
  · simp [endCode,nock_exec,ana_at,safe_at,safe_gate,hs,hq,past_at,past_gate,ht',hp,copy_at,copy_gate,hc]
  · simp [endCode,nock_exec,ana_at,safe_at,safe_gate,hs,hq,past_at,past_gate,ht',hp,copy_at,copy_gate,hc]

end
end Formalization.Link.Workers.Run
