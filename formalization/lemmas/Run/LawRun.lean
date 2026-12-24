import lemmas.Run.LawsSix
import lemmas.Run.OracleAt

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (RUN) and the frame law as Props

`SpecRun.lean` sections 5 and 8.  Restated on 2026-12-15 for the compiler of `005da1b5`: the requests carry
forms (`Run.lean`), and (RUN) reads "for every form of the need handed back there is a form of the goal's need".
(DEF) of SPEC-SIX section 6 is not restated here: its executable form marked the open `%6`s by the test register
of `+fork`, which the compiler no longer has.  No theorem here. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {ans : CallAns}

/-! ## 5. (RUN) -/

/-- **(FOL)** at the subject `x` (SPEC-CASES section 5.5, finding F-G of 2026-12-16): at every direct call of
`nm` that a run from `x` meets, a formula part that is `+safe-fol-fol` returns.  The code of a direct call does
not run such a formula part (Hoon line 4092: the product is not used, the formula is the bell's), and the plain
interpreter runs it, so (RUN) needs that it does not crash.  The Hoon says why it does not at line 1040: "Nomm 0
is safe for fol-fol, since all executable code is required to be present in the subject".  The guard
`+safe-fol-fol` stays: a formula part that is not safe is run by the code too.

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
subject that fits its bell, and its formula part returns the formula of the bell when it returns.  And (FOL),
since 2026-12-16: a formula part that the code does not run returns (`FolAt`).  Take the parts of a `Fits` by
the lemmas `Fits.six`, `Fits.seven`, `Fits.two`, `Fits.simple`, not by its definition. -/
def Fits (code : Bell → Option Nomm) (nm : Nomm) (subj : Noun) (gul : Noun := A 0) : Prop :=
  (∃ (P : Noun → Prop) (f : Noun), Annot libT code P f nm ∧ P subj) ∧ FolAt (gul := gul) code nm subj

/-- **The oracle is blind where (RUN) is** (the second half of what (RUN) takes of the oracle, decided on
2026-12-16 after the witnesses `X1-blind.lean` and `X2-mean.lean` of track RN1).

(a) A callee called in its subject version does not see its subject outside its need: on two subjects that have
the same parts at the need of the bell in `env` it answers the same, up to the content of mean frames.  A failed
try of an open soft call hands the callee a subject that `+soft-cons` builds from the registers of the callee's
need and, where the need has nothing, from what the bell knows.  Which nodes are tried depends on how the noun
reached the soft entry (`+mede` goes into a constant, `+kern` records it whole), so two sides of (RUN) may build
two subjects that differ where the need has nothing.  The clause is not restricted to subjects that fit the
bell: the compiled subject version reads its subject only through the registers of its need whatever the subject
is, and the law of `[%1 k]` does not know that the constant fits the bell.

(b) The oracle does not see the content of mean frames: on two traces that are the same up to that content it
answers the same, up to that content.  (RUN) is up to the content of mean frames, and after a failed try of a
deferred `%mean` the two sides hold two such traces.

Both clauses are owed where `OracleOK` is discharged, at the finish of a function, from the callee's own law: its
code reads only the registers of its need, and reads no trace. -/
def OracleBlind (O : Oracle σ) (need : Bell → Option NeedOrd) : Prop :=
  (∀ st b nd x y t gul, need b = some nd → sameOn nd x y = true →
    sameAnswer (O.call st b true [x] t gul) (O.call st b true [y] t gul)) ∧
  (∀ st b m vals t t' gul, t.map blurFrame = t'.map blurFrame →
    sameAnswer (O.call st b m vals t gul) (O.call st b m vals t' gul))

/-- **(ORACLE-S)** (finding F-F of track RN1, 2026-12-16; the ops `%csl`, `%csf`, `%csm` of Hoon lines 4026 to
4037, the second block of a call at `mono` `&`, lines 4069 to 4080, and `+soft-cons`).  A callee called in its
subject version answers as the code table does on EVERY subject that fits its bell, up to the content of mean
frames, whether or not the subject has the parts of the callee's need.  (The first clause of `OracleOK` says it
of the subjects that have those parts only.)  The subject version is the code that takes the subject whole and
takes it apart itself: a persistently memoized call (a memo key that is a cell) calls it, and so does a call at
`mono` `&` whose subject lacks a part of the need. -/
def OracleSub (O : Oracle σ) (code : Bell → Option Nomm) : Prop :=
  ∀ st b nm x t gul r m, code b = some nm → SkaModel.Fits b.less x → nommF libT gul code m t x nm = some r →
    sameAnswer (O.call st b true [x] t gul) (some (r, st))

/-- The oracle answers a direct call as the code table does, on the subject `x` whose parts are the arguments, up
to the content of mean frames (a trap of `+mink` holds the whole subject, and the arguments do not determine it),
and an indirect call as `+mink`; it is blind where (RUN) is (`OracleBlind`, since 2026-12-16); and its subject
version answers on every subject that fits the bell (`OracleSub`, since 2026-12-16). -/
def OracleOK (O : Oracle σ) (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) : Prop :=
  (∀ st b nm x vals t gul r m, code b = some nm → (need b).bind (fun nd => split nd x) = some vals →
    nommF libT gul code m t x nm = some r →
    sameAnswer (O.call st b false vals t gul) (some (r, st)) ∧
    sameAnswer (O.call st b true [x] t gul) (some (r, st))) ∧
  (∀ st u f gul r m, minkF libT gul m [] u f = some r → O.nok st u f gul = some (r, st)) ∧
  OracleBlind O need ∧ OracleSub O code

variable {blQ : Type} {blT : Frame → blQ} {blO : Frame → Frame} {blG : Trace → Prop} [BlurAt blT blO blG]

/-- The model of `$` of `+run`: `runLCS2` for `mono` `|`, `runLCHR` for `mono` `&`, the two runs that the link
files tie to the pill (`comp_run_softChain2` of `Compiler/CompRunSoftChain2.lean`, `cu_gate_hintM` of
`Compiler/CompUnaryHint.lean`).  Track SR1 had `runLCH` for `mono` `&`, which is `runLCHR` where no callee has a
ring (`runLCHR_noRing`): at a callee with a ring the call op is `%caf` / `%jmf`, and only `runLCHR` emits it. -/
def runModel (mono : Bool) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (nm : Nomm)
    (goal : CGoalL LS) (region : List Nat) : CMS TM (NextL LS) :=
  if mono then liftS (runLCHR env snd true sup nm goal region) else runLCS2 env snd sup nm goal region

/-- **(RUN)**, with the riders `rs`: on the left their sure parts are fetched at `then.nex`, on the right at the
target of the goal.  The need handed back is met in the form `f`, the goal's need in the form `f'`. -/
def eqRUNA (ans : CallAns) (gul : Noun) (w : World σ) (code : Bell → Option Nomm) (fuel : Nat) (s0 s1 : GenSf TM) (nm : Nomm) (goal : CGoalL LS)
    (nex : NextL LS) (subj : Noun) (f f' : Form) (rs : List Rider) : Eqn :=
  RunNex (gul := gul) w s1 nex subj f (riders nex.th.there rs) ≐
  match nommA libT gul ans fuel w.trace subj nm with
  | some (Tone.zero v) => K (gul := gul) w s0 goal v f' rs
  | r => r

/-- `eqRUNA` at the answers of the reference itself, in the text it had before the answers were a
parameter: the form that `lemmas/Fin`, `lemmas/Total` and `lemmas/Bwd` read (`lemmas/RunS/RunRef.lean` gives it
from `eqRUNA`). -/
def eqRUN (w : World σ) (code : Bell → Option Nomm) (fuel : Nat) (s0 s1 : GenSf TM) (nm : Nomm) (goal : CGoalL LS)
    (nex : NextL LS) (subj : Noun) (f f' : Form) (rs : List Rider) (gul : Noun := A 0) : Eqn :=
  RunNex (gul := gul) w s1 nex subj f (riders nex.th.there rs) ≐
  match nommF libT gul code fuel w.trace subj nm with
  | some (Tone.zero v) => K (gul := gul) w s0 goal v f' rs
  | r => r

def lawRUNA (ans : CallAns) (gul : Noun) (mono : Bool) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) : Prop :=
  ∀ (s0 s1 : GenSf TM) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS),
    runModel mono env snd sup nm goal region s0 = some (nex, s1) →
    ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
      w.ok s0 (goalNeeds goal ++ rs.map (·.1)) = true → OracleAtA w.O ans gul code env fuel 0 → Fits (gul := gul) code nm subj →
      (∀ r ∈ rs, ridesOn env.cod nm r.1 r.2.1 = true) →
      (nommA libT gul ans fuel w.trace subj nm).isSome = true →
      ∃ f', (eqRUNA ans gul w code fuel s0 s1 nm goal nex subj f f' rs).blur.holdsIn w s1

/-! ## 8. Frame -/

/-- The blocks that a goal lets the code of `$` change: its target, the lazy blocks of its need, and for such a
block of a soft call the `head` of that call, where `+crash-need` puts an immediate (line 5989). -/
def goalBlocks (s : GenSf TM) : CGoalL LS → List Nat
  | CGoalL.next laz th =>
    let os := th.there :: (entries (A 0) laz whole).map (·.o)
    os ++ os.filterMap fun o => (HoonMap.get s.soft o).map (·.head)
  | _ => []

/-- What law 8 says of a call of `$` from `s` to `s'`: every old block outside `goalBlocks` is the same, and so is
every old key of `cond`. -/
def frameOK (s s' : GenSf TM) (goal : CGoalL LS) : Bool :=
  (TreapMap.tap s.g.blocks).all (fun e =>
    (goalBlocks s goal).contains e.1 || decide (HoonMap.get s'.g.blocks e.1 = some e.2)) &&
  (TreapMap.tap s.g.cond).all fun e => decide (HoonMap.get s'.g.cond e.1 = some e.2)

/-- **LawA 8, frame.** -/
def lawFrame (mono : Bool) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) : Prop :=
  ∀ (s0 s1 : GenSf TM) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS),
    runModel mono env snd sup nm goal region s0 = some (nex, s1) → stateOK s0 (goalNeeds goal) = true →
    frameOK s0 s1 goal = true

end Formalization.SkaModel.RunSpec
