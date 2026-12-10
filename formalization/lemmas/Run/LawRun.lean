import lemmas.Run.LawsSix

/-! # (RUN), the frame law and (DEF) as Props

`SpecRun.lean` sections 5 and 8, unchanged, except that `topRun` (the instance of the stack-aware run of
`checks/Ska/SectCountRun.lean`, for which `lawDEF` is false) is left in the harness.  No theorem here. -/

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

/-- The oracle answers a direct call as the code table does, on the subject `x` whose parts are the arguments, up
to the content of mean frames (a trap of `+mink` holds the whole subject, and the arguments do not determine it),
and an indirect call as `+mink`. -/
def OracleOK (O : Oracle σ) (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) : Prop :=
  (∀ st b nm x vals t gul r m, code b = some nm → (need b).bind (fun nd => split nd x) = some vals →
    nommF libT gul code m t x nm = some r →
    sameAnswer (O.call st b false vals t gul) (some (r, st)) ∧
    sameAnswer (O.call st b true [x] t gul) (some (r, st))) ∧
  (∀ st u f gul r m, minkF libT gul m [] u f = some r → O.nok st u f gul = some (r, st))

/-- The model of `$` of `+run`: `runLCS2` for `mono` `|`, `runLCHR` for `mono` `&`, the two runs that the link
files tie to the pill (`comp_run_softChain2` of `Compiler/CompRunSoftChain2.lean`, `cu_gate_hintM` of
`Compiler/CompUnaryHint.lean`).  Track SR1 had `runLCH` for `mono` `&`, which is `runLCHR` where no callee has a
ring (`runLCHR_noRing`): at a callee with a ring the call op is `%caf` / `%jmf`, and only `runLCHR` emits it. -/
def runModel (mono : Bool) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (nm : Nomm)
    (goal : CGoalL LS) (region : List Nat) : CMS TM (NextL LS) :=
  if mono then liftS (runLCHR env snd true sup nm goal region) else runLCS2 env snd sup nm goal region

/-- **(RUN)**, with the riders `rs`: on the left their sure parts are fetched at `then.nex`, on the right at the
target of the goal. -/
def eqRUN (w : World σ) (code : Bell → Option Nomm) (fuel : Nat) (s0 s1 : GenSf TM) (nm : Nomm) (goal : CGoalL LS)
    (nex : NextL LS) (subj : Noun) (rs : List (Lazy LS × Noun)) : Eqn :=
  RunNex w s1 nex subj (riders nex.th.there rs) ≐
  match nommF libT (A 0) code fuel w.trace subj nm with
  | some (Tone.zero v) => K w s0 goal v rs
  | r => r

def lawRUN (mono : Bool) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) : Prop :=
  ∀ (s0 s1 : GenSf TM) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS),
    runModel mono env snd sup nm goal region s0 = some (nex, s1) →
    ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List (Lazy LS × Noun)) (fuel : Nat),
      w.ok s0 (goalNeeds goal ++ rs.map (·.1)) = true → OracleOK w.O code env.need → Fits code nm subj →
      (∀ r ∈ rs, ridesOn env.cod nm r.1 r.2 = true) →
      (nommF libT (A 0) code fuel w.trace subj nm).isSome = true →
      (eqRUN w code fuel s0 s1 nm goal nex subj rs).blur.holdsIn w s1

/-! ## 8. Frame and (DEF) -/

/-- The blocks that a goal lets the code of `$` change: its target, the lazy blocks of its need, and for such a
block of a soft call the `head` of that call, where `+crash-need` puts an immediate (line 5989). -/
def goalBlocks (s : GenSf TM) : CGoalL LS → List Nat
  | CGoalL.next laz th =>
    let os := th.there :: (entries (A 0) laz).map (·.o)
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

/-! ## (DEF) -/

/-- The mark of an open `%6` in the contexts of its branch runs: the cond before the branches, the yes branch's goal
target (it hops to the join block), the region of the branches. -/
def sixCx (cb : TM (Nat × List Nat)) (o0 : Nat) (rb : List Nat) : Cx :=
  Cx.run { (gen0 : Comp.Gen TM) with cond := cb } (CGoalL.next (ofSure Sure.bunt) (jmp0 o0)) rb 0 0

def hopOf (bl : TM Blob) (o : Nat) : Option Nat :=
  match HoonMap.get bl o with
  | some b => (match b.fin with | Termin.hop t => some t.there | _ => Option.none)
  | Option.none => Option.none

/-- The open `%6`s of the contexts, innermost first: `(region, cond before, join block, the %6's goal target)`. -/
def opensOf (bl : TM Blob) (cx : List Cx) : List (Nat × TM (Nat × List Nat) × Nat × Nat) :=
  cx.filterMap fun c => match c with
    | Cx.run g0 (CGoalL.next _ j) (rid :: _) _ _ =>
        (hopOf bl j.there).bind fun jn => (hopOf bl jn).map fun th => (rid, g0.cond, jn, th)
    | _ => Option.none

abbrev Rd := Nat × Nat

/-- A read of `x`: its definition through `cond`, excused by the `k`-th open `%6` (from 1) when the proxy was made
during its branches with a tag outside its region, else `0`. -/
def rdOf (cond : TM (Nat × List Nat)) (os : List (Nat × TM (Nat × List Nat) × Nat × Nat)) (x : Nat) : Rd :=
  match HoonMap.get cond x with
  | Option.none => (x, 0)
  | some (d, tag) =>
    match (os.zipIdx.find? fun (o, _) => (HoonMap.get o.2.1 x).isNone && !(tag.contains o.1)) with
    | some (_, k) => (d, k + 1)
    | Option.none => (d, 0)

/-- The reads live at the entry of block `o` (before its parameters), excused reads of the `k`-th open `%6` dropped at
its join block. -/
def liveB (bl : TM Blob) (rd : Nat → Rd) (joins : List (Nat × Nat)) : Nat → TM (List Rd) → Nat → List Rd × TM (List Rd)
  | 0, memo, _ => ([], memo)
  | fuel + 1, memo, o =>
    match HoonMap.get memo o with
    | some l => (l, memo)
    | Option.none =>
      match HoonMap.get bl o with
      | Option.none => ([], memo)
      | some b =>
        let (out, memo) := (Opt.getJmps b.fin).foldl (fun (acc, m) j =>
          let (l, m) := liveB bl rd joins fuel m j.there
          (acc ++ l, m)) (([] : List Rd), memo)
        let live := (out ++ (Opt.finRegs b.fin).map rd).eraseDups
        let live := b.body.reverse.foldl (fun lv op =>
          let lv := match Opt.aliasDst op with
            | some d => lv.filter (·.1 != d)
            | Option.none => lv
          (lv ++ (Opt.aliasReads op).map rd).eraseDups) live
        let live := live.filter fun x => !(b.par.contains x.1)
        let live := live.filter fun x => !(joins.any fun (k, j) => j == o && x.2 == k)
        (live, HoonMap.put memo o live)

/-- (DEF) for the stack `St` and the contexts `cx`: `(targets, live defined registers, 1 if a register has two
definitions, a sample of the live defined: (target, register, excuse))`. -/
def defCheck (cx : List Cx) (St : Stk) (s : GenSf TM) : Nat × Nat × Nat × List (Nat × Nat × Nat) :=
  let bl := s.g.blocks
  let os := opensOf bl cx
  let joins := os.zipIdx.map fun (o, k) => (k + 1, o.2.2.1)
  let pTgts := os.map fun o => o.2.2.2
  let isP (e : El) : Bool := match e.1 with
    | CGoalL.next laz th => laz.fork.isEmpty && laz.bond.isEmpty && laz.sure.ned == Need.none &&
        (HoonSet.toList laz.sure.lok).isEmpty && pTgts.contains th.there
    | _ => false
  let tgts := St.flatMap fun e => if isP e then [] else match e.1 with
    | CGoalL.next _ th => [th.there]
    | CGoalL.pick z o => [z.there, o.there]
    | CGoalL.done => []
  let defs := defsOf s
  let rd := rdOf s.g.cond os
  let fuel := (TreapMap.tap bl).length + 2
  let (bad, smp, _) := tgts.foldl (fun (n, sm, memo) t =>
    let (l, memo) := liveB bl rd joins fuel memo t
    let v := l.filter fun x => defs.contains x.1
    (n + v.length, sm ++ (v.take 2).map (fun x => (t, x.1, x.2)), memo)) (0, ([] : List (Nat × Nat × Nat)),
      (HoonMap.empty : TM (List Rd)))
  (tgts.length, bad, if defs.length == defs.eraseDups.length then 0 else 1, smp.take 4)


/-- (DEF) holds at the stack `St` in the state `s`: no register has two definitions, and no register that is live
at a held target has a definition. -/
def defOK (cx : List Cx) (St : Stk) (s : GenSf TM) : Bool :=
  let (_, bad, two, _) := defCheck cx St s
  bad == 0 && two == 0

/-- A wrapper of the sub-runs that fails where (DEF) fails at the entry or at the return of one. -/
def wrDef : WrS := fun cx R Gs f goal region s =>
  if !(defOK cx ((goal, R) :: Gs) s) then Option.none else
  (f cx goal region s).bind fun (nex, s') => if defOK cx ((nex.goal, R) :: Gs) s' then some (nex, s') else Option.none

/-- The wrapper that does nothing. -/
def wrId : WrS := fun cx _ _ f goal region s => f cx goal region s

/-- **(DEF)** at the entry and at the return of every `$` of a compile, for a top-level run `top` that takes the
wrapper of its sub-runs: where the plain run answers, the run that checks (DEF) answers.  For `topRun` (the run
`runS`, whose contexts do not mark the open `%6`s) this is false, because the exception of SPEC-SIX section 6 needs
the marks.  The executed run is the generated copy of `runS` that puts `sixCx` in the contexts of the branch runs. -/
def lawDEF (top : WrS → Nomm → Option (NextL LS × GenSf TM)) : Prop :=
  ∀ nm : Nomm, (top wrId nm).isSome = true → (top wrDef nm).isSome = true

end Formalization.SkaModel.RunSpec
