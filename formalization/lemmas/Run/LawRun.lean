import lemmas.Run.LawsSix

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

/-! ## 5. (RUN) -/

/-- The annotation of `nm` holds on the subject: every direct call of `nm` meets a subject that fits its bell. -/
def Fits (code : Bell → Option Nomm) (nm : Nomm) (subj : Noun) : Prop :=
  ∃ (P : Noun → Prop) (f : Noun), Annot libT code P f nm ∧ P subj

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

/-- The oracle answers a direct call as the code table does, on the subject `x` whose parts are the arguments, up
to the content of mean frames (a trap of `+mink` holds the whole subject, and the arguments do not determine it),
and an indirect call as `+mink`; and it is blind where (RUN) is (`OracleBlind`, since 2026-12-16). -/
def OracleOK (O : Oracle σ) (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) : Prop :=
  (∀ st b nm x vals t gul r m, code b = some nm → (need b).bind (fun nd => split nd x) = some vals →
    nommF libT gul code m t x nm = some r →
    sameAnswer (O.call st b false vals t gul) (some (r, st)) ∧
    sameAnswer (O.call st b true [x] t gul) (some (r, st))) ∧
  (∀ st u f gul r m, minkF libT gul m [] u f = some r → O.nok st u f gul = some (r, st)) ∧
  OracleBlind O need

/-- The model of `$` of `+run`: `runLCS2` for `mono` `|`, `runLCHR` for `mono` `&`, the two runs that the link
files tie to the pill (`comp_run_softChain2` of `Compiler/CompRunSoftChain2.lean`, `cu_gate_hintM` of
`Compiler/CompUnaryHint.lean`).  Track SR1 had `runLCH` for `mono` `&`, which is `runLCHR` where no callee has a
ring (`runLCHR_noRing`): at a callee with a ring the call op is `%caf` / `%jmf`, and only `runLCHR` emits it. -/
def runModel (mono : Bool) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (nm : Nomm)
    (goal : CGoalL LS) (region : List Nat) : CMS TM (NextL LS) :=
  if mono then liftS (runLCHR env snd true sup nm goal region) else runLCS2 env snd sup nm goal region

/-- **(RUN)**, with the riders `rs`: on the left their sure parts are fetched at `then.nex`, on the right at the
target of the goal.  The need handed back is met in the form `f`, the goal's need in the form `f'`. -/
def eqRUN (w : World σ) (code : Bell → Option Nomm) (fuel : Nat) (s0 s1 : GenSf TM) (nm : Nomm) (goal : CGoalL LS)
    (nex : NextL LS) (subj : Noun) (f f' : Form) (rs : List Rider) : Eqn :=
  RunNex w s1 nex subj f (riders nex.th.there rs) ≐
  match nommF libT (A 0) code fuel w.trace subj nm with
  | some (Tone.zero v) => K w s0 goal v f' rs
  | r => r

def lawRUN (mono : Bool) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) : Prop :=
  ∀ (s0 s1 : GenSf TM) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS),
    runModel mono env snd sup nm goal region s0 = some (nex, s1) →
    ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
      w.ok s0 (goalNeeds goal ++ rs.map (·.1)) = true → OracleOK w.O code env.need → Fits code nm subj →
      (∀ r ∈ rs, ridesOn env.cod nm r.1 r.2.1 = true) →
      (nommF libT (A 0) code fuel w.trace subj nm).isSome = true →
      ∃ f', (eqRUN w code fuel s0 s1 nm goal nex subj f f' rs).blur.holdsIn w s1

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

/-- **Law 8, frame.** -/
def lawFrame (mono : Bool) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) : Prop :=
  ∀ (s0 s1 : GenSf TM) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS),
    runModel mono env snd sup nm goal region s0 = some (nex, s1) → stateOK s0 (goalNeeds goal) = true →
    frameOK s0 s1 goal = true

end Formalization.SkaModel.RunSpec
