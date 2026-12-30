import proofs.Link.Run.RunSM
import proofs.Link.Entries.Tail

namespace Formalization.Link.Entries.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Nary
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
open Lazy SkaModel.RunSpec SkaModel.Raw

variable (L : LongB FinMap) (j : JX FinMap Total.Regs)

def shapeFor (who : Bell) := (Cold.model L j who).bind (inputShape who)
def bakedFor (who : Bell) := (shapeFor L j who).bind fun t => bakeNeedOrd t who.less

def localSureFor (who : Bell) : Option NeedOrd := do
  let n ← Cold.model L j who
  let .mk k _ := who.less | Option.none
  let (l,_) ← runShape (S := LS) (Shape.dropEnv (codeTabOf L.code)) n .done rsSt0
  sureOfS l.sure.ned l.sure.lok k

theorem localSureFor_eq {who : Bell} {sur : NeedOrd} (h : Body.LocalSure L j who sur) :
    localSureFor L j who = some sur := by
  obtain ⟨_,_,_,_,_,hm,hk,_,hl,hu⟩ := h
  simp [localSureFor,hm,hk,hl,hu]

def env : CallEnv where
  need := bakedFor L j
  sure x := (localSureFor L j x).getD .none
  pure x := ((codeTabOf L.code).pure x).getD false
  ring := Treap.get j.cole
  cod := (codeTabOf L.code).pure
  sof := Drv.sofTestS (codeTabOf L.code).pure (fun x => (localSureFor L j x).getD .none)
  konst x := (meanKonstC (codeTabOf L.code) x).getD Option.none

def prepareArgs (p q : Nomm) (lay : Lay) (who : Bell) (key : Option Noun) (a : Sock) :
    Option (Nary.Entry × NeedOrd × Bool) := do
  let v ← layOf p lay
  let t ← shapeFor L j who
  let baked ← bakedFor L j who
  let sur ← localSureFor L j who
  let z ← route key v t baked sur who.less
  let need ← needSoft z.need sur who.less
  let hp ← hinted (codeTabOf L.code).pure p
  let hq ← hinted (codeTabOf L.code).pure q
  pure (z,sur,softResult v z a need hp hq)

def invoke (R : RunFn) (p q : Nomm) (who : Bell) (key : Option Noun) (goal : CGoalL LS)
    (region : List Nat) (z : Nary.Entry) (sur : NeedOrd) (sf : Bool) : CMS TM (NextL LS) := do
  let n ← liftS (needOrdAllocRegs z.need)
  let o ← blocks goal who key (Treap.get j.cole who) z sf sur n
  let arg ← argStep n o region
  let fol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt,arg.th⟩
    else R q (.next (ofSure Sure.bunt) arg.th) region : CMS TM (NextL LS))
  let past ← liftS (pastL (codeTabOf L.code).pure fol p region)
  let sub ← R p (.next arg.laz past.th) region
  copyLS sub past.laz

def unused (pure : Bool) : CGoalL LS → Bool
  | .next l _ => pure && noneEquivalentL l
  | _ => false

def step (mode : Bool) (R : Lay → RunFn) (lay : Lay) (nm : Nomm) (goal : CGoalL LS)
    (region : List Nat) : CMS TM (NextL LS) :=
  let next := fun n => stepS (env L j) (sndOf (codeTabOf L.code).nomm) (R lay) n goal region
  match nm with
  | .n7 p q =>
    match layOf p lay with
    | .none => crashS
    | .some v => do
      let nx ← R v q goal region
      R lay p nx.goal region
  | .n2 p q (some (who,key,a)) =>
    if unused ((env L j).pure who) goal then next nm else
      match prepareArgs L j p q lay who key a with
      | .none => crashS
      | .some (z,sur,sf) => invoke L j (R lay) p q who key goal region z sur sf
  | .mean p who q body _ =>
    if mode && ((env L j).konst who).isNone then next (.n11d Tag.mean p q body) else next nm
  | _ => next nm

def run (mode : Bool) : Nat → Lay → RunFn
  | 0 => fun _ _ _ _ => crashS
  | k+1 => step L j mode (run mode k)

end
end Formalization.Link.Entries.Run
