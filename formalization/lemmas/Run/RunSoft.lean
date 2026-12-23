import lemmas.Run.LawRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (RUN) at a state with open soft calls: the open code with the soft step (Phase E, 2026-12-15)

`Run` of `Run.lean` reads a state with open soft calls as the state that `+soft-done` would make of it.  That
reading gives a request at a soft label no meaning of its own, and the two sides of a law close two different
states.  The reading here keeps the open code as it is and gives the block of the bond of an open soft call two
steps of its own (`SPEC-SOFT-2026-12-15.md`):

1. ON ENTRY to the block of the bond, the nouns that are taken apart for the call (`takenAt`: those that `+soft-ask`
   has recorded, each read from its register, and those of the requests at the soft labels of the call) are cut
   (`softCut`).  A cell that is this function's own, or one that the callee reads first thing, is fetched: when it
   is not there the run crashes with the trace there, and so it does when the noun of a request lacks a part
   that the request looks at.  Any other cell of the callee's is tried: the registers below it receive their parts
   when the noun has them all, and 0 when it has not.  Every `%this` and `%both` register that a need names
   receives its noun (since 2026-12-16 17:53, repair (A) of F-H; see `fillOwn`).
2. AFTER THE BODY of the block of the bond, when a try has failed, the callee runs in its subject version on the
   subject that has each noun of a failed try whole at its node and the callee's other registers at their places
   (`subjectOf`).  A tail call ends there, a call puts the product in `pro` and goes on from `out`, a deferred
   `%mean` pushes the subject as its trap and goes on from `out`.

`RunS` is the run with these steps.  Nothing is recorded, nothing is closed, no block and no register is made.
`SoftEmitLaw` is what `+soft-done` then computes: the closed state runs as the open state does.

DEFINITIONS AND PROPS ONLY. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {ans : CallAns}

/-! ## 1. The run with two hooks at a block -/

/-- What one block gives: an outcome, or the state, the store, the trace and the next jump. -/
abbrev BOut (σ : Type) := (Tone × σ) ⊕ (σ × Regs × Trace × Jmp)

/-- What a block does besides its requests and its ops.  `fill o m`: on entry to the block `o`, after its
parameters and the requests at it, the store becomes this one (`some none`: a crash with the trace there, `none`:
stuck).  `jump o st m tr`: after the body of the block `o`, `some none`: the terminator runs, `some (some x)`: `x`
in its place, `none`: stuck. -/
structure Hook (σ : Type) where
  fill : Nat → Regs → Option (Option Regs)
  jump : Nat → σ → Regs → Trace → Option (Option (BOut σ))

/-- The open code `bl` from the jump `j` under the requests `rq`, as `runFrom`, with the hooks of `X` on entry to a
block and after its body. -/
def runSoft (O : Oracle σ) (bl : TM Blob) (X : Hook σ) (rq : List Req) (scry : Noun) (st : σ) (regs : Regs)
    (trace : Trace) (j : Jmp) : Option (Tone × σ) :=
  (HoonMap.get bl j.there) >>= fun b =>
  (evalPass j.args b.par regs) >>= fun regs1 =>
  match (rq.filter (·.o == j.there)).foldlM fillReq regs1 with
  | Option.none => some (Tone.two trace, st)
  | some regs2 =>
    (X.fill j.there regs2) >>= fun en =>
    match en with
    | Option.none => some (Tone.two trace, st)
    | some regs3 =>
      (runOps O scry st regs3 trace b.body) >>= fun (ton, regs, trace, st) =>
        match ton with
        | Tone.zero _ =>
          (X.jump j.there st regs trace) >>= fun w =>
          (match w with
          | some (Sum.inl r) => some r
          | some (Sum.inr (st', regs', trace', j')) => runSoft O bl X rq scry st' regs' trace' j'
          | Option.none =>
            (match b.fin with
            | Termin.lti n r z o => (read r regs) >>= fun v =>
                runSoft O bl X rq scry st regs trace
                  (if (match v with | Noun.atom a => decide (a < n) | _ => false) then z else o)
            | Termin.clq r z o => (read r regs) >>= fun v =>
                runSoft O bl X rq scry st regs trace (match v with | Noun.cell _ _ => z | Noun.atom _ => o)
            | Termin.eqq l r z o => (read l regs) >>= fun x => (read r regs) >>= fun y =>
                runSoft O bl X rq scry st regs trace (if x = y then z else o)
            | Termin.brn r z o => (read r regs) >>= fun v =>
                if v = A 0 then runSoft O bl X rq scry st regs trace z
                else if v = A 1 then runSoft O bl X rq scry st regs trace o
                else some (Tone.two trace, st)
            | Termin.brz r z o => (read r regs) >>= fun v =>
                runSoft O bl X rq scry st regs trace (if v = A 0 then z else o)
            | Termin.hop t => runSoft O bl X rq scry st regs trace t
            | Termin.jmp a v => (v.mapM (read · regs)) >>= fun vs => O.call st a false vs trace scry
            | Termin.jmf a v _ => (v.mapM (read · regs)) >>= fun vs => O.call st a false vs trace scry
            | Termin.jsp a r => (read r regs) >>= fun v => O.call st a true [v] trace scry
            | Termin.jsf a r _ => (read r regs) >>= fun v => O.call st a true [v] trace scry
            | Termin.don r => (read r regs) >>= fun v => some (Tone.zero v, st)
            | Termin.bom _ => some (Tone.two trace, st)))
        | _ => some (ton, st)
partial_fixpoint

/-! ## 2. A noun taken apart for a soft call -/

/-- A noun that is taken apart at the block of the bond of a soft call: the noun, the need whose registers receive
its parts, the axes that it must have a part at (its looks), and its place: the part of the noun at the axis `pre`
is the part at the axis `node` of the subject that the call gives its callee (`node` 0: no part of the noun is the
callee's). -/
structure Taken where
  v : Noun
  ned : Need
  lok : List Nat
  node : Nat
  pre : Nat

/-- What the cut of a noun gives: the registers that receive a noun (`own`: register, noun), and the failed tries
(`tries`: the node, the atom there, and the need whose registers receive 0).  (Until 2026-12-16 `tries` held
every try, failed or not: the node, the noun there, and the need that its parts met all at once or not at all.
`fillTries` and `tryFails` are as they were: of a failed try, whose noun is an atom against a cell of the need,
`fillTries` gives 0 to the registers and `tryFails` is true.) -/
structure Cut where
  own : List (Nat × Noun)
  tries : List (Nat × Noun × Need)

/-- The need holds no `%lax` (`+soft-fits` and `+soft-cut` crash on one, `%lax-in-a-request`). -/
def noLax : Need → Bool
  | Need.none => true
  | Need.this _ => true
  | Need.pair h t => noLax h && noLax t
  | Need.both _ h t => noLax h && noLax t
  | Need.lax _ _ _ _ => false

/-- **The cut of a noun** (the meaning of a request at a soft label), with a try PER CELL (since 2026-12-16):
the noun `v` is to meet `ned`, the part of `v` at `pre` being the node `node` of the callee's subject.  The
register of a `%this` and of a `%both` receives its noun whole.  Where the need has a cell and the noun has one,
the cut goes into both halves, each on its own.  Where the need has a cell and the noun has an atom: a cell above
the node or beside the way to it is this function's own, and a cell at a node that the callee reads first thing
(`+sure-at`) is the callee's first read, so the cut is `none`, a crash.  At any other node it is a FAILED TRY at
that node: the registers below that cell receive 0, and the callee will get the atom whole at that node.

So the cut is a homomorphism in the noun: the cut of `[a b]` against `[h t]` is the cut of `a` against `h`
together with the cut of `b` against `t`.  That is what makes the arms that go into a cell statically exact
(`+mede` into a constant, `+soft-split` into a cons).  Until 2026-12-16 a try was all or nothing below its node
(a cell at a node that is not read first thing was ONE try, whatever the noun), as the closed code of
`+soft-emit` tries a recorded noun.  Under that reading (RUN) was false of `[%1 [1 2]]` toward a soft entry with
the need `[[r0 r1] ~]` for an oracle that sees its subject outside the need (witness `X1-blind.lean` of track
RN1), and with the need `[[r0 r1] r2]` in a state whose code reads `r2` after the call (witness
`X3-reads-mirrors.lean.txt`).  The difference between the two readings is paid once, in (SOFT-EMIT) and where a
soft call is born. -/
def softCut (sur : NeedOrd) (k : Sock) : Need → Noun → Nat → Nat → Option Cut
  | Need.none, _, _, _ => some ⟨[], []⟩
  | Need.lax _ _ _ _, _, _, _ => some ⟨[], []⟩
  | Need.this r, v, _, _ => some ⟨[(r, v)], []⟩
  | Need.pair h t, Noun.atom n, node, pre =>
    if node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k ≠ some true then some ⟨[], [(node, Noun.atom n, Need.pair h t)]⟩
    else Option.none
  | Need.pair h t, Noun.cell a b, node, pre =>
    let hv := (softHalves node pre).getD ((0, 1), (0, 1))
    (softCut sur k h a hv.1.1 hv.1.2).bind fun x =>
      (softCut sur k t b hv.2.1 hv.2.2).map fun y => ⟨x.own ++ y.own, x.tries ++ y.tries⟩
  | Need.both r h t, Noun.atom n, node, pre =>
    if node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k ≠ some true then
      some ⟨[(r, Noun.atom n)], [(node, Noun.atom n, Need.pair h t)]⟩
    else Option.none
  | Need.both r h t, Noun.cell a b, node, pre =>
    let hv := (softHalves node pre).getD ((0, 1), (0, 1))
    (softCut sur k h a hv.1.1 hv.1.2).bind fun x =>
      (softCut sur k t b hv.2.1 hv.2.2).map fun y =>
        ⟨(r, Noun.cell a b) :: (x.own ++ y.own), x.tries ++ y.tries⟩

/-- The cut of one taken noun: a crash too when the noun lacks a part at an axis that is looked at (as `fillReq`
has it for a request at a block). -/
def cutOne (sur : NeedOrd) (k : Sock) (t : Taken) : Option Cut :=
  if t.lok.all (fun a => (slot? a t.v).isSome) then softCut sur k t.ned t.v t.node t.pre else Option.none

/-- The cut of every noun of a list; `none`, a crash, when one of them crashes. -/
def cutAll (sur : NeedOrd) (k : Sock) (ts : List Taken) : Option Cut :=
  (ts.mapM (cutOne sur k)).map fun cs => ⟨cs.flatMap (·.own), cs.flatMap (·.tries)⟩

/-- Every register of `own` receives its noun, as the real `+soft-cut` moves the noun into every `%this` and
`%both` register that the need of a request names (Hoon line 5754), the callee's or not.  (Until 2026-12-16
17:53 only the registers of the callee's need received a noun.  That was false of a soft entry whose register a
cons or an edit had split: `+soft-split` and `+soft-into` put `con h t r` into the block of the bond with two
new registers `h` and `t`, which are no registers of the callee's need and are the needs of the halves; finding
F-H, SPEC-CASES-2026-12-16 section 7.5, repair (A).  A register that `+sure-require-look` made for a look of a
recorded request now receives the part of the noun that the look names.  Nothing reads it.) -/
def fillOwn (own : List (Nat × Noun)) (m : Regs) : Regs :=
  own.foldl (fun m x => HoonMap.put m x.1 (some x.2)) m

/-- The try has failed: its noun lacks a part that its need names. -/
def tryFails (t : Nat × Noun × Need) : Bool := (fillNeed whole t.2.2 t.2.1 HoonMap.empty).isNone

/-- The tries in order: the registers of a need receive the parts of its noun when the noun has them all, and 0
when it has not (`+soft-try`, Hoon line 5643). -/
def fillTries (tries : List (Nat × Noun × Need)) (m : Regs) : Regs :=
  tries.foldl (fun m t => match fillNeed whole t.2.2 t.2.1 m with
    | some m' => m'
    | Option.none => rests (fun _ => A 0) (flattenNeed t.2.2) m) m

/-- The request `q` at a soft label of a call: its noun, its need and its looks, at the place that its label
names (`$soft-part`).  `none`, stuck: the need holds a `%lax`. -/
def takePend (s : GenSf TM) (q : Req) : Option Taken :=
  (HoonMap.get s.sofp q.o).bind fun p =>
    if noLax q.sur.ned then some ⟨q.v, q.sur.ned, HoonSet.toList q.sur.lok, p.node, p.pre⟩ else Option.none

/-- A recorded request `[src ned at pre]` of a soft call (`+soft-ask`, Hoon line 5397): its noun is read from
`src`, seen through `cond.gen`.  Its looks are registers of its need by then (`+sure-require-look`). -/
def takeRec (u : Nat → Nat) (m : Regs) (x : Nat × Need × Nat × Nat) : Option Taken :=
  if noLax x.2.1 then (read (u x.1) m).map fun v => ⟨v, x.2.1, [], x.2.2.1, x.2.2.2⟩ else Option.none

/-- The request is at a soft label of the call `o`. -/
def atBond (s : GenSf TM) (o : Nat) (q : Req) : Bool :=
  match HoonMap.get s.sofp q.o with
  | some p => p.o == o
  | Option.none => false

/-- **The nouns taken apart at the block `o` of the soft call `e`**: the recorded ones, oldest first, then those
of the requests at the soft labels of the call.  `none`: stuck (a register without a value, a `%lax` in a
need). -/
def takenAt (s : GenSf TM) (rq : List Req) (o : Nat) (e : SoftCall) (m : Regs) : Option (List Taken) :=
  (e.req.reverse.mapM (takeRec (unproxy s.g.cond) m)).bind fun a =>
    ((rq.filter (atBond s o)).mapM (takePend s)).map fun b => a ++ b

/-- **The entry to the block of the bond** of the soft call `e`: the nouns are cut, a missing cell that is fetched
is a crash (`some none`), else the registers receive their nouns and the tries are made. -/
def softFill (s : GenSf TM) (rq : List Req) (o : Nat) (e : SoftCall) (m : Regs) : Option (Option Regs) :=
  (takenAt s rq o e m).map fun ts =>
    (cutAll e.sur e.b.less ts).map fun c => fillTries c.tries (fillOwn c.own m)

/-- The subject of the callee of a soft call (`+soft-cons`, Hoon line 5807, as a meaning): the noun of a failed
try whole at its node (`tom`: node, noun), a register of the callee's need at its place, the cons of the two halves
at a pair, and where the need has nothing what the callee's bell knows.  `none`: stuck. -/
def subjectOf (tom : List (Nat × Noun)) (m : Regs) : Need → Nat → Sock → Option Noun
  | ned, axe, k => match tom.lookup axe with
    | some v => some v
    | Option.none => match ned with
      | Need.this r => read r m
      | Need.both r _ _ => read r m
      | Need.none => (match k with
        | Sock.mk _ d => some d
        | Sock.void => Option.none)
      | Need.lax _ _ _ _ => Option.none
      | Need.pair h t =>
        (subjectOf tom m h (Hoon.pegF axe 2) (So.hed k)).bind fun a =>
          (subjectOf tom m t (Hoon.pegF axe 3) (So.tel k)).map fun b => Noun.cell a b

/-- `softKno` reads the kind and the bell alone. -/
theorem softKno_congr {e e' : SoftCall} (hkin : e'.kin = e.kin) (hb : e'.b = e.b) : softKno e' = softKno e := by
  unfold Comp.softKno; rw [hkin, hb]

/-- For a call and a tail call `kno` is the callee's sock. -/
theorem softKno_ne {e : SoftCall} (h : e.kin ≠ 2) : softKno e = e.b.less := if_neg h

/-- For a deferred `%mean` `kno` knows axis 2 as the arm's formula. -/
theorem softKno_two {e : SoftCall} (h : e.kin = 2) :
    softKno e = So.knit (Sock.mk Cape.yes e.b.fol) (So.tel e.b.less) := if_pos h

theorem softKno_mk0 (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd) (plain hd la pro out : Nat)
    (aux : Option (Nat × Noun)) (key : Option Noun) (req : List (Nat × Need × Nat × Nat)) :
    softKno (⟨0, b, rin, ned, sur, plain, hd, la, pro, out, aux, key, req⟩ : SoftCall) = b.less := rfl

theorem softKno_mk1 (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd) (plain hd la pro out : Nat)
    (aux : Option (Nat × Noun)) (key : Option Noun) (req : List (Nat × Need × Nat × Nat)) :
    softKno (⟨1, b, rin, ned, sur, plain, hd, la, pro, out, aux, key, req⟩ : SoftCall) = b.less := rfl

theorem softKno_mk2 (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd) (plain hd la pro out : Nat)
    (aux : Option (Nat × Noun)) (key : Option Noun) (req : List (Nat × Need × Nat × Nat)) :
    softKno (⟨2, b, rin, ned, sur, plain, hd, la, pro, out, aux, key, req⟩ : SoftCall) =
      So.knit (Sock.mk Cape.yes b.fol) (So.tel b.less) := rfl

/-- **After the body of the block of the bond** of the soft call `e`: when no try has failed the terminator runs
(`some none`), and the open code goes on to the plain call.  When one has, the callee runs in its subject version
on `subjectOf`: a tail call (kind 1) is the callee's answer, a call (kind 0) puts the product in `pro` and goes on
from `out`, a deferred `%mean` (kind 2) pushes the subject as its trap and goes on from `out`. -/
def softJump (O : Oracle σ) (scry : Noun) (s : GenSf TM) (rq : List Req) (o : Nat) (e : SoftCall) (st : σ)
    (m : Regs) (tr : Trace) : Option (Option (BOut σ)) :=
  (takenAt s rq o e m).bind fun ts =>
    (cutAll e.sur e.b.less ts).bind fun c =>
      let tom := (c.tries.filter tryFails).map fun t => (t.1, t.2.1)
      if tom = [] then some Option.none else
      (subjectOf tom m e.ned 1 (softKno e)).bind fun S =>
        if e.kin = 1 then (O.call st e.b true [S] tr scry).map fun r => some (Sum.inl r)
        else if e.kin = 0 then
          (O.call st e.b true [S] tr scry).bind fun r =>
            (afterCall r.2 m tr e.pro r.1).map fun x =>
              some (match x.1 with
                | Tone.zero _ => Sum.inr (x.2.2.2, x.2.1, x.2.2.1, jmp0 e.out)
                | _ => Sum.inl (x.1, x.2.2.2))
        else if e.kin = 2 then some (some (Sum.inr (st, m, (Tag.mean, S) :: tr, jmp0 e.out)))
        else Option.none

/-- **The hooks of a state**: at the block of the bond of an open soft call `softFill` and `softJump`, at every
other block nothing. -/
def softX (O : Oracle σ) (scry : Noun) (s : GenSf TM) (rq : List Req) : Hook σ where
  fill o m := match HoonMap.get s.soft o with
    | Option.none => some (some m)
    | some e => softFill s rq o e m
  jump o st m tr := match HoonMap.get s.soft o with
    | Option.none => some Option.none
    | some e => softJump O scry s rq o e st m tr

/-! ## 3. `RunS` -/

/-- **`RunS g t (requests)`**: the outcome of the open code of the state from the jump `t`, the soft calls open.
A request at a block is honoured on entry to it, as in `Run`.  A request at a soft label is honoured on entry to
the block of the bond of its call. -/
def RunS (w : World σ) (s : GenSf TM) (t : Jmp) (rq : List Req) (gul : Noun := A 0) : Option Tone :=
  (runSoft w.O (unpM s.g) (softX w.O gul s (rq ++ w.frames)) (rq ++ w.frames) gul w.st w.store w.trace t).map
    (·.1)

/-- `RunS g then.nex (laz.nex @ v  and  more)`. -/
def RunNexS (w : World σ) (s : GenSf TM) (nex : NextL LS) (v : Noun) (f : Form) (more : List Req := []) (gul : Noun := A 0) :
    Option Tone :=
  RunS (gul := gul) w s nex.th (about v nex.th.there nex.laz f ++ more)

/-- `K` of `Run.lean` with `RunS`. -/
def KS (w : World σ) (s : GenSf TM) (goal : CGoalL LS) (v : Noun) (f : Form) (rs : List Rider := []) (gul : Noun := A 0) :
    Option Tone :=
  match goal with
  | CGoalL.next laz th => RunS (gul := gul) w s th (about v th.there laz f ++ riders th.there rs)
  | CGoalL.done => some (Tone.zero v)
  | CGoalL.pick z o =>
    if v = A 0 then RunS (gul := gul) w s z (riders z.there rs) else if v = A 1 then RunS (gul := gul) w s o (riders o.there rs)
    else crash w

/-! ## 4. The statements -/

/-- The open soft calls of a state are well placed: the block of the bond of each is a block, its `out` (of a
call or a deferred `%mean`) is a block, the registers of its need and of the needs of its recorded requests, the
registers that those requests read, and its `pro` are below `re-gen`, and every soft label names an open
call. -/
def softOK (s : GenSf TM) : Bool :=
  (TreapMap.tap s.soft).all (fun x =>
    (HoonMap.get s.g.blocks x.1).isSome &&
    (x.2.kin == 1 || (HoonMap.get s.g.blocks x.2.out).isSome) &&
    (flattenNeed x.2.ned).all (· < s.g.re) && (x.2.kin != 0 || x.2.pro < s.g.re) &&
    x.2.req.all (fun r => r.1 < s.g.re && (flattenNeed r.2.1).all (· < s.g.re))) &&
  (TreapMap.tap s.sofp).all fun x => (HoonMap.get s.soft x.2.o).isSome

/-- `stateOK` of `Run.lean` where an entry of a need may be at a soft label: every label that `ls` names is a
block that is not the block of the bond of a soft call, or a soft label of the state; and `softOK`. -/
def stateOKS (s : GenSf TM) (ls : List (Lazy LS)) : Bool :=
  (TreapMap.tap s.g.blocks).all (fun e => e.1 < s.g.bo && (e.2.par ++ Opt.blockDefs e.2).all (· < s.g.re)) &&
  (TreapMap.tap s.g.cond).all (fun e => e.1 < s.g.re && e.2.1 < s.g.re) &&
  softOK s &&
  ls.all fun l => laxOK l && (lazyRegs l).all (· < s.g.re) &&
    (entries (A 0) l whole).all fun q =>
      ((HoonMap.get s.g.blocks q.o).isSome && (HoonMap.get s.soft q.o).isNone) || (HoonMap.get s.sofp q.o).isSome

/-- The premises that every law shares, with soft labels: `stateOKS` and `World.old`. -/
def World.okS (w : World σ) (s : GenSf TM) (ls : List (Lazy LS)) : Bool := stateOKS s ls && w.old s ls

/-- **(RUN) with the soft calls open**: `eqRUNA` of `LawRun.lean` with `RunS` on both sides. -/
def eqRUNSA (ans : CallAns) (gul : Noun) (w : World σ) (code : Bell → Option Nomm) (fuel : Nat) (s0 s1 : GenSf TM) (nm : Nomm)
    (goal : CGoalL LS) (nex : NextL LS) (subj : Noun) (f f' : Form) (rs : List Rider) : Eqn :=
  RunNexS (gul := gul) w s1 nex subj f (riders nex.th.there rs) ≐
  match nommA libT gul ans fuel w.trace subj nm with
  | some (Tone.zero v) => KS (gul := gul) w s0 goal v f' rs
  | r => r

/-- `eqRUNSA` at the answers of the reference itself, in the text it had before the answers were a
parameter: the form that `lemmas/Fin`, `lemmas/Total` and `lemmas/Bwd` read (`lemmas/RunS/RunRef.lean` gives it
from `eqRUNSA`). -/
def eqRUNS (w : World σ) (code : Bell → Option Nomm) (fuel : Nat) (s0 s1 : GenSf TM) (nm : Nomm)
    (goal : CGoalL LS) (nex : NextL LS) (subj : Noun) (f f' : Form) (rs : List Rider) (gul : Noun := A 0) : Eqn :=
  RunNexS (gul := gul) w s1 nex subj f (riders nex.th.there rs) ≐
  match nommF libT gul code fuel w.trace subj nm with
  | some (Tone.zero v) => KS (gul := gul) w s0 goal v f' rs
  | r => r

/-- **(RUN) at every state**: `lawRUNA` with `RunS`, the conclusion up to the content of mean frames whether or not
a soft call is open. -/
def lawRUNSA (ans : CallAns) (gul : Noun) (mono : Bool) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) : Prop :=
  ∀ (s0 s1 : GenSf TM) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS),
    runModel mono env snd sup nm goal region s0 = some (nex, s1) →
    ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
      w.okS s0 (goalNeeds goal ++ rs.map (·.1)) = true → OracleAtA w.O ans gul code env fuel 0 → Fits (gul := gul) code nm subj →
      (∀ r ∈ rs, ridesOn env.cod nm r.1 r.2.1 = true) →
      (nommA libT gul ans fuel w.trace subj nm).isSome = true →
      ∃ f', (eqRUNSA ans gul w code fuel s0 s1 nm goal nex subj f f' rs).blur.holds

/-- The blocks that a goal lets the code of `$` change, with soft labels: its target, the lazy blocks of its need,
and for an entry at a soft label the block of the bond of its call (where `+lerf` puts the moves, Hoon line 4922)
and the `head` of that call (where `+crash-need` puts an immediate, line 6111). -/
def goalBlocksS (s : GenSf TM) : CGoalL LS → List Nat
  | CGoalL.next laz th =>
    let os := th.there :: (entries (A 0) laz whole).map (·.o)
    os ++ os.flatMap fun o => match HoonMap.get s.sofp o with
      | some p => p.o :: ((HoonMap.get s.soft p.o).map (·.head)).toList
      | Option.none => []
  | _ => []

/-- `frameOK` of `LawRun.lean` with `goalBlocksS`. -/
def frameOKS (s s' : GenSf TM) (goal : CGoalL LS) : Bool :=
  (TreapMap.tap s.g.blocks).all (fun e =>
    (goalBlocksS s goal).contains e.1 || decide (HoonMap.get s'.g.blocks e.1 = some e.2)) &&
  (TreapMap.tap s.g.cond).all fun e => decide (HoonMap.get s'.g.cond e.1 = some e.2)

/-- **LawA 8, frame, with soft labels.** -/
def lawFrameS (mono : Bool) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) : Prop :=
  ∀ (s0 s1 : GenSf TM) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS),
    runModel mono env snd sup nm goal region s0 = some (nex, s1) → stateOKS s0 (goalNeeds goal) = true →
    frameOKS s0 s1 goal = true ∧ softOK s1 = true

/-- The state can be closed under the requests: `+soft-done` does not crash on it. -/
def Closes (w : World σ) (s : GenSf TM) (rq : List Req) : Bool :=
  ((softRecord (rq ++ w.frames) s w.store []).bind fun x => softDone softEmit TreapMap.tap x.1).isSome

/-- **(SOFT-EMIT), what `+soft-done` computes.**  A state that `+soft-done` closes runs, closed, as the open state
does with the soft steps, up to the content of mean frames, for an oracle that does not see the callee's subject
outside its need. -/
def SoftEmitLaw (w : World σ) (s : GenSf TM) (t : Jmp) (rq : List Req) (gul : Noun := A 0) : Prop :=
  Closes w s rq = true → SoftBlind w.O s → blur (Run (gul := gul) w s t rq) = blur (RunS (gul := gul) w s t rq)

/-- **With no soft call open and no soft label `RunS` is `Run`.** -/
def RunSFree (w : World σ) (s : GenSf TM) (t : Jmp) (rq : List Req) (gul : Noun := A 0) : Prop :=
  softFree s = true → (∀ l, HoonMap.get s.sofp l = Option.none) → RunS (gul := gul) w s t rq = Run (gul := gul) w s t rq

/-! ## 5. The laws of SPEC-SIX and SPEC-LAX with the soft calls open

The equations of `LawsSix.lean` with `RunS` for `Run`.  Each law is the one of `LawsSix.lean` with its equation
here, and it concludes the equation itself at every state (`Eqn.holds`): no premise on the oracle, no blur. -/

/-- LawA 1, `+kerf`, with `RunS`.  At a soft entry `+kern` records the request (`+soft-ask`) and retires the
label: the recorded request is the request at the label. -/
def eqKerfS (w : World σ) (s s' : GenSf TM) (nex : NextL LS) (out pro : Nat) (v : Noun) (gul : Noun := A 0) : Eqn :=
  RunS (gul := gul) (w.holding pro v) s' (jmp0 out) [] ≐ RunNexS (gul := gul) w s nex v whole

def lawKerfS (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (nex : NextL LS) (out pro : Nat), kerfS nex s = some ((out, pro), s') →
    ∀ {σ : Type} (w : World σ) (v : Noun), w.okS s [nex.laz] = true → (eqKerfS (gul := gul) w s s' nex out pro v).holds

/-- LawA 2, `+fork-sure`, with `RunS`. -/
def eqForkSureS (w : World σ) (s s' : GenSf TM) (sur : Sure LS) (o : Nat) (suri : Sure LS) (oi : Nat) (v : Noun)
    (f f' : Form) (gul : Noun := A 0) : Eqn :=
  RunS (gul := gul) w s' (jmp0 oi) [⟨oi, suri, v, f⟩] ≐ RunS (gul := gul) w s (jmp0 o) [⟨o, sur, v, f'⟩]

/-- LawA 4, `+sect`, with `RunS`. -/
def eqSectS (w : World σ) (s s' : GenSf TM) (lazy : Lazy LS) (b : Nat) (nexi : NextL LS) (v : Noun) (f : Form) (gul : Noun := A 0) :
    Eqn :=
  RunS (gul := gul) w s' (jmp0 b) (about v b lazy f) ≐ RunNexS (gul := gul) w s nexi v f

/-- LawA 6, `+copy`, with `RunS`. -/
def eqCopyS (w : World σ) (s s' : GenSf TM) (first : NextL LS) (second : Lazy LS) (nex : NextL LS) (v : Noun)
    (f f' : Form) (gul : Noun := A 0) : Eqn :=
  RunNexS (gul := gul) w s' nex v f ≐ RunNexS (gul := gul) w s first v f' (about v first.th.there second f')

/-- L2, `+copy-need-make-ops`, with `RunS`. -/
def eqCopyNeedS (w : World σ) (s s' : GenSf TM) (o : Nat) (l r ned : Need) (v : Noun) (j : Jmp) (rq : List Req)
    (f f' : Form) (gul : Noun := A 0) : Eqn :=
  RunS (gul := gul) w s' j (⟨o, nedS ned, v, f⟩ :: rq) ≐ RunS (gul := gul) w s j (⟨o, nedS l, v, f'⟩ :: ⟨o, nedS r, v, f'⟩ :: rq)

/-- L5, `+meet`, with `RunS`. -/
def eqMeetS (w : World σ) (s s' : GenSf TM) (o : Nat) (l t : Need) (v : Noun) (j : Jmp) (rq : List Req)
    (f f' : Form) (gul : Noun := A 0) : Eqn :=
  RunS (gul := gul) (w.having l v f) s' j rq ≐ RunS (gul := gul) (w.having l v f) s j (⟨o, nedS t, v, f'⟩ :: rq)

/-- L6, `+lerf`, where it answers `[~ nex']`, with `RunS`.  At a soft entry that moves alone meet, the moves go
to the block of the bond and the label is retired: the moves are the request at the label. -/
def eqLerfS (w : World σ) (s s' : GenSf TM) (nex nex' : NextL LS) (v : Noun) (f f' : Form) (gul : Noun := A 0) : Eqn :=
  RunNexS (gul := gul) w s' nex' v f ≐ RunNexS (gul := gul) w s nex v f'

def lawLerfS (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (nex nex' : NextL LS) (q r : Nomm) (lo : NeedOrd),
    lerfS nex q r s = some (some nex', s') → loOf nex.laz q r = some lo →
    ∀ {σ : Type} (w : World σ) (v : Noun) (f : Form), w.okS s [nex.laz] = true → hasPartsOrd lo v = true →
      ∃ f', (eqLerfS (gul := gul) w s s' nex nex' v f f').holds

/-- **The gate of `+lerf` at one entry** (`lerfGateS`), soft or not: a run from any block under any other
requests, with the need `l` met for the noun, as with the request of the entry. -/
def eqLerfGateS (w : World σ) (s s' : GenSf TM) (l : Need) (o : Nat) (sur : Sure LS) (v : Noun) (j : Jmp)
    (rq : List Req) (f f' : Form) (gul : Noun := A 0) : Eqn :=
  RunS (gul := gul) (w.having l v f) s' j rq ≐ RunS (gul := gul) (w.having l v f) s j (⟨o, sur, v, f'⟩ :: rq)

/-- **The gate of `+kern` at one entry** (`kernGateS`), soft or not: a run from any block under any other
requests, with the noun in `r`, as with the request of the entry. -/
def eqKernGateS (w : World σ) (s s' : GenSf TM) (r o oLaz : Nat) (sur : Sure LS) (v : Noun) (j : Jmp)
    (rq : List Req) (gul : Noun := A 0) : Eqn :=
  RunS (gul := gul) (w.holding r v) s' j rq ≐ RunS (gul := gul) (w.holding r v) s j (⟨oLaz, sur, v, whole⟩ :: rq)

end Formalization.SkaModel.RunSpec
