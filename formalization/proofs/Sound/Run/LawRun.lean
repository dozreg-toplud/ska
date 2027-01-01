import proofs.Sound.Run.LawsSix
import proofs.Sound.Run.OracleAt

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (RUN) and the frame law as Props

The requests carry
forms (`Run.lean`), and (RUN) reads "for every form of the need handed back there is a form of the goal's need".
No theorem here. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {ans : CallAns}

/-! ## 5. (RUN) -/

/-- **(FOL)** at the subject `x`: at every direct call of `nm` that a run from `x` meets, a formula part that is
`+safe-fol-fol` returns.  The code of a direct call does not run such a formula part (Hoon line 4787: the product is
not used, the formula is the bell's), and the plain interpreter runs it, so (RUN) needs that it does not crash.  The
Hoon says why it does not at line 1096: "Nomm 0 is safe for fol-fol, since all executable code is required to be
present in the subject".  The guard `+safe-fol-fol` stays: a formula part that is not safe is run by the code too.

The walk is the walk of the plain interpreter: every part of a nomm is run on the subject of the nomm, but the
tail of a `%7`, which is run on the products of its head. -/
def FolAt (code : Bell → Option Nomm) : Nomm → Noun → (gul : Noun := A 0) → Prop
  | Nomm.cons p q, x, gul => FolAt (gul := gul) code p x ∧ FolAt (gul := gul) code q x
  | Nomm.n0 _, _, gul => True
  | Nomm.n1 _, _, gul => True
  | Nomm.n2 p q Option.none, x, gul => FolAt (gul := gul) code p x ∧ FolAt (gul := gul) code q x
  | Nomm.n2 p q (some _), x, gul => FolAt (gul := gul) code p x ∧ FolAt (gul := gul) code q x ∧
      (safeFolFol q = true → ∀ m t r, nommF libT gul code m t x q = some r → ∃ g, r = Tone.zero g)
  | Nomm.n3 p, x, gul => FolAt (gul := gul) code p x
  | Nomm.n4 p, x, gul => FolAt (gul := gul) code p x
  | Nomm.n5 p q, x, gul => FolAt (gul := gul) code p x ∧ FolAt (gul := gul) code q x
  | Nomm.n6 p q r, x, gul => FolAt (gul := gul) code p x ∧ FolAt (gul := gul) code q x ∧ FolAt (gul := gul) code r x
  | Nomm.n7 p q, x, gul => FolAt (gul := gul) code p x ∧
      ∀ m t v, nommF libT gul code m t x p = some (Tone.zero v) → FolAt (gul := gul) code q v
  | Nomm.n10 _ v q, x, gul => FolAt (gul := gul) code v x ∧ FolAt (gul := gul) code q x
  | Nomm.n11s _ q _, x, gul => FolAt (gul := gul) code q x
  | Nomm.n11d _ h q _, x, gul => FolAt (gul := gul) code h x ∧ FolAt (gul := gul) code q x
  | Nomm.n12 p q, x, gul => FolAt (gul := gul) code p x ∧ FolAt (gul := gul) code q x
  | Nomm.mean p _ q _ _, x, gul => FolAt (gul := gul) code p x ∧ FolAt (gul := gul) code q x

/-- **What (RUN) takes of the subject.**  The annotation of `nm` holds on it: every direct call of `nm` meets a
subject that fits its bell, and its formula part returns the formula of the bell when it returns.  And (FOL): a
formula part that the code does not run returns (`FolAt`).  Take the parts of a `Fits` by the lemmas `Fits.six`,
`Fits.seven`, `Fits.two`, `Fits.simple`, not by its definition. -/
def Fits (code : Bell → Option Nomm) (nm : Nomm) (subj : Noun) (gul : Noun := A 0) : Prop :=
  (∃ (P : Noun → Prop) (f : Noun), Annot libT code P f nm ∧ P subj) ∧ FolAt (gul := gul) code nm subj

variable {blQ : Type} {blT : Frame → blQ} {blO : Frame → Frame} {blG : Trace → Prop} [BlurAt blT blO blG]

/-- The model of `$` of `+run`: `runLCS2` for `mono` `|`, `runLCHR` for `mono` `&`, the two runs that the link files
tie to the pill.  At a callee with a ring the call op is `%caf` / `%jmf`, which `runLCHR` emits. -/
def runModel (mono : Bool) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm)
    (goal : CGoalL LS) (region : List Nat) : CMS TM (NextL LS) :=
  if mono then liftS (runLCHR env snd true nm goal region) else runLCS2 env snd nm goal region

/-- **(RUN)**, with the riders `rs`: on the left their sure parts are fetched at `then.nex`, on the right at the
target of the goal.  The need handed back is met in the form `f`, the goal's need in the form `f'`. -/
def eqRUNA (ans : CallAns) (gul : Noun) (w : World σ) (code : Bell → Option Nomm) (fuel : Nat) (s0 s1 : GenSf TM) (nm : Nomm) (goal : CGoalL LS)
    (nex : NextL LS) (subj : Noun) (f f' : Form) (rs : List Rider) (mine : Rets := Rets.one) : Eqn :=
  RunNex (gul := gul) w s1 nex subj f (riders nex.th.there rs) ≐
  match nommA libT gul ans fuel w.trace subj nm with
  | some (Tone.zero v) => K (gul := gul) w s0 goal v f' rs (mine := mine)
  | r => r

/-- `eqRUNA` at the answers of the reference itself, in the text it had before the answers were a
parameter: the form that `proofs/Sound/Compile`, `proofs/Total` and `proofs/Sound/Backward` read (`proofs/Sound/Run/RunRef.lean` gives it
from `eqRUNA`). -/
def eqRUN (w : World σ) (code : Bell → Option Nomm) (fuel : Nat) (s0 s1 : GenSf TM) (nm : Nomm) (goal : CGoalL LS)
    (nex : NextL LS) (subj : Noun) (f f' : Form) (rs : List Rider) (gul : Noun := A 0)
    (mine : Rets := Rets.one) : Eqn :=
  RunNex (gul := gul) w s1 nex subj f (riders nex.th.there rs) ≐
  match nommF libT gul code fuel w.trace subj nm with
  | some (Tone.zero v) => K (gul := gul) w s0 goal v f' rs (mine := mine)
  | r => r

end Formalization.SkaModel.RunSpec
