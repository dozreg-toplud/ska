import proofs.Sound.Run.LawRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (RUN) at a state with open soft calls: the open code with the soft step

`Run` of `Run.lean` reads a state with open soft calls as the state that `+soft-done` would make of it.  That reading
gives a request at a soft label no meaning of its own, and the two sides of a law close two different states.  The
reading here keeps the open code as it is and gives the block of the bond of an open soft call two steps of its own:

1. ON ENTRY to the block of the bond, the nouns that are taken apart for the call (`takenAt`: those that `+soft-ask`
   has recorded, each read from its register, and those of the requests at the soft labels of the call) are cut
   (`softCut`).  A cell that is this function's own, or one that the callee reads first thing, is fetched: when it is
   not there the run crashes with the trace there, and so it does when the noun of a request lacks a part that the
   request looks at.  Any other cell of the callee's is tried: the registers below it receive their parts when the
   noun has them all, and 0 when it has not.  Every `%this` and `%both` register that a need names receives its noun
   (see `fillOwn`).
2. AFTER THE BODY of the block of the bond, when a try has failed, the callee runs in its subject version on the
   subject that has each noun of a failed try whole at its node and the callee's other registers at their places
   (`subjectOf`).  A tail call ends there, a call puts the parts of the product in `pros` and goes on from `out`, a deferred
   `%mean` pushes the subject as its trap and goes on from `out`.

`RunS` is the run with these steps.  Nothing is recorded, nothing is closed, no block and no register is made.
The law of `+soft-emit` is about what `+soft-done` then computes: the closed state runs as the open state does.

DEFINITIONS AND PROPS ONLY. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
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
            | Termin.dox v n => (v.mapM (read · regs)) >>= fun vs => (n.box vs) >>= fun w => some (Tone.zero w, st)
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
(`tries`: the node, the atom there, and the need whose registers receive 0).  (Of a failed try, whose noun is an atom
against a cell of the need, `fillTries` gives 0 to the registers and `tryFails` is true.) -/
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

/-- **The cut of a noun** (the meaning of a request at a soft label), with a try PER CELL:
the noun `v` is to meet `ned`, the part of `v` at `pre` being the node `node` of the callee's subject.  The
register of a `%this` and of a `%both` receives its noun whole.  Where the need has a cell and the noun has one,
the cut goes into both halves, each on its own.  Where the need has a cell and the noun has an atom: a cell above
the node or beside the way to it is this function's own, and a cell at a node that the callee reads first thing
(`+sure-at`) is the callee's first read, so the cut is `none`, a crash.  At any other node it is a FAILED TRY at
that node: the registers below that cell receive 0, and the callee will get the atom whole at that node.

So the cut is a homomorphism in the noun: the cut of `[a b]` against `[h t]` is the cut of `a` against `h`
together with the cut of `b` against `t`.  That is what makes the arms of the compiler that go into a cell statically exact
(`+mede` into a constant, `+soft-split` into a cons).  The closed code of `+soft-emit` reads a try another way: a recorded noun is tried
all or nothing below its node.  Under that reading (RUN) would be false of `[%1 [1 2]]` toward a soft entry with
the need `[[r0 r1] ~]` for an oracle that sees its subject outside the need, and with the need `[[r0 r1] r2]` in a
state whose code reads `r2` after the call.  The difference between the two readings is made once, in (SOFT-EMIT) and where a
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

/-- Every register of `own` receives its noun, as the real `+soft-cut` moves the noun into every `%this` and `%both`
register that the need of a request names, the callee's or not.  (Not only the registers of the
callee's need receive a noun: a cons or an edit may have split the register of a soft entry.  `+soft-split` and
`+soft-into` put `con h t r` into the block of the bond with two new registers `h` and `t`, which are no registers of
the callee's need and are the needs of the halves.  A register that `+sure-require-look` made for a look of a recorded
request receives the part of the noun that the look names.  Nothing reads it.) -/
def fillOwn (own : List (Nat × Noun)) (m : Regs) : Regs :=
  own.foldl (fun m x => HoonMap.put m x.1 (some x.2)) m

/-- The try has failed: its noun lacks a part that its need names. -/
def tryFails (t : Nat × Noun × Need) : Bool := (fillNeed whole t.2.2 t.2.1 HoonMap.empty).isNone

/-- The tries in order: the registers of a need receive the parts of its noun when the noun has them all, and 0
when it has not (`+soft-try`). -/
def fillTries (tries : List (Nat × Noun × Need)) (m : Regs) : Regs :=
  tries.foldl (fun m t => match fillNeed whole t.2.2 t.2.1 m with
    | some m' => m'
    | Option.none => rests (fun _ => A 0) (flattenNeed t.2.2) m) m

/-- The request `q` at a soft label of a call: its noun, its need and its looks, at the place that its label
names (`$soft-part`).  `none`, stuck: the need holds a `%lax`. -/
def takePend (s : GenSf TM) (q : Req) : Option Taken :=
  (HoonMap.get s.sofp q.o).bind fun p =>
    if noLax q.sur.ned then some ⟨q.v, q.sur.ned, HoonSet.toList q.sur.lok, p.node, p.pre⟩ else Option.none

/-- A recorded request `[src ned at pre]` of a soft call (`+soft-ask`): its noun is read from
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

/-- The subject of the callee of a soft call (`+soft-cons`, as a meaning): the noun of a failed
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

theorem softKno_mk0 (b : Bell) (rin : Option Ring) (ned : Need) (sur : NeedOrd) (plain hd la : Nat)
    (pros : List Nat) (ret : Rets) (out : Nat)
    (aux : Option Noun) (key : Option Noun) (req : List (Nat × Need × Nat × Nat)) :
    softKno (⟨0, b, rin, ned, sur, plain, hd, la, pros, ret, out, aux, key, req⟩ : SoftCall) = b.less := rfl

theorem softKno_mk1 (b : Bell) (rin : Option Ring) (ned : Need) (sur : NeedOrd) (plain hd la : Nat)
    (pros : List Nat) (ret : Rets) (out : Nat)
    (aux : Option Noun) (key : Option Noun) (req : List (Nat × Need × Nat × Nat)) :
    softKno (⟨1, b, rin, ned, sur, plain, hd, la, pros, ret, out, aux, key, req⟩ : SoftCall) = b.less := rfl

theorem softKno_mk2 (b : Bell) (rin : Option Ring) (ned : Need) (sur : NeedOrd) (plain hd la : Nat)
    (pros : List Nat) (ret : Rets) (out : Nat)
    (aux : Option Noun) (key : Option Noun) (req : List (Nat × Need × Nat × Nat)) :
    softKno (⟨2, b, rin, ned, sur, plain, hd, la, pros, ret, out, aux, key, req⟩ : SoftCall) =
      So.knit (Sock.mk Cape.yes b.fol) (So.tel b.less) := rfl

/-- The registers `pros` receive the nouns `vs`, in order. -/
def storeParts (pros : List Nat) (vs : List Noun) (m : Regs) : Regs :=
  (pros.zip vs).foldl (fun m x => store x.1 x.2 m) m

/-- **The product of the subject version of a soft call**, which is one noun, received in the registers `pros` of
the product by the shape `ret` that the callee returns it in (`+conv` on the cold path of `+soft-emit`): the
registers receive the parts of the noun (`+eval-parts`, `Rets.parts`).  A noun that is no cell where the shape has
a pair is a crash with the trace there (the `%cel` of `+conv`).  With the shape `~` and one register it is
`afterCall`. -/
def afterParts (st : σ) (regs : Regs) (trace : Trace) (pros : List Nat) (ret : Rets) :
    Tone → Option (Tone × Regs × Trace × σ)
  | Tone.zero p =>
    (match ret.parts p with
    | some vs => some (Tone.zero (A 0), storeParts pros vs regs, trace, st)
    | Option.none => some (Tone.two trace, regs, trace, st))
  | Tone.one b => some (Tone.one b, regs, trace, st)
  | Tone.two tr => some (Tone.two tr, regs, trace, st)

/-- **The answer of a tail call of the subject version**, whose product this function returns by the shape `ret`: the
closed block takes the product apart by `ret` (`+conv`) and returns the parts, so a noun that is no cell where the
shape has a pair is a crash with the trace there (the `%cel` of `+conv`).  Every other answer is the callee's.  With
the shape `~` it is the callee's answer (`fitRet_one`, by `rfl`). -/
def fitRet : Rets → Trace → Tone × σ → Tone × σ
  | Rets.one, _, r => r
  | Rets.pair p q, tr, r =>
    match r.1 with
    | Tone.zero v => if ((Rets.pair p q).parts v).isSome then r else (Tone.two tr, r.2)
    | _ => r

@[simp] theorem fitRet_one (tr : Trace) (r : Tone × σ) : fitRet Rets.one tr r = r := rfl

/-- The product that has the parts of the shape is the answer. -/
theorem fitRet_some {ret : Rets} {v : Noun} {vs : List Noun} (h : ret.parts v = some vs) (tr : Trace) (st : σ) :
    fitRet ret tr (Tone.zero v, st) = (Tone.zero v, st) := by
  cases ret with
  | one => rfl
  | pair p q => show (if _ then _ else _) = _; rw [h]; rfl

/-- The product that has not the parts of the shape is a crash with the trace there. -/
theorem fitRet_none {ret : Rets} {v : Noun} (h : ret.parts v = none) (tr : Trace) (st : σ) :
    fitRet ret tr (Tone.zero v, st) = (Tone.two tr, st) := by
  cases ret with
  | one => cases h
  | pair p q => show (if _ then _ else _) = _; rw [h]; rfl

/-- The shape keeps an answer that is no product. -/
theorem fitRet_oneT (ret : Rets) (tr : Trace) (b : Noun) (st : σ) :
    fitRet ret tr (Tone.one b, st) = (Tone.one b, st) := by cases ret <;> rfl

theorem fitRet_two (ret : Rets) (tr t : Trace) (st : σ) :
    fitRet ret tr (Tone.two t, st) = (Tone.two t, st) := by cases ret <;> rfl

/-- The shape keeps the state. -/
theorem fitRet_snd (ret : Rets) (tr : Trace) (r : Tone × σ) : (fitRet ret tr r).2 = r.2 := by
  obtain ⟨t, st⟩ := r
  cases t with
  | zero v =>
    cases h : ret.parts v with
    | none => rw [fitRet_none h]
    | some vs => rw [fitRet_some h]
  | one b => rw [fitRet_oneT]
  | two t => rw [fitRet_two]

/-- **After the body of the block of the bond** of the soft call `e`: when no try has failed the terminator runs
(`some none`), and the open code goes on to the plain call.  When one has, the callee runs in its subject version
on `subjectOf`: a tail call (kind 1) is the callee's answer by the shape `ret` (`fitRet`), a call (kind 0) puts the parts of the product by the
shape `ret` in the registers `pros` (`afterParts`) and goes on from `out`, a deferred `%mean` (kind 2) pushes the
subject as its trap and goes on from `out`. -/
def softJump (O : Oracle σ) (scry : Noun) (s : GenSf TM) (rq : List Req) (o : Nat) (e : SoftCall) (st : σ)
    (m : Regs) (tr : Trace) : Option (Option (BOut σ)) :=
  (takenAt s rq o e m).bind fun ts =>
    (cutAll e.sur e.b.less ts).bind fun c =>
      let tom := (c.tries.filter tryFails).map fun t => (t.1, t.2.1)
      if tom = [] then some Option.none else
      (subjectOf tom m e.ned 1 (softKno e)).bind fun S =>
        if e.kin = 1 then (O.call st e.b true [S] tr scry).map fun r => some (Sum.inl (fitRet e.ret tr r))
        else if e.kin = 0 then
          (O.call st e.b true [S] tr scry).bind fun r =>
            (afterParts r.2 m tr e.pros e.ret r.1).map fun x =>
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
def KS (w : World σ) (s : GenSf TM) (goal : CGoalL LS) (v : Noun) (f : Form) (rs : List Rider := []) (gul : Noun := A 0)
    (mine : Rets := Rets.one) : Option Tone :=
  match goal with
  | CGoalL.next laz th => RunS (gul := gul) w s th (about v th.there laz f ++ riders th.there rs)
  | CGoalL.done => doneK w mine v
  | CGoalL.pick z o =>
    if v = A 0 then RunS (gul := gul) w s z (riders z.there rs) else if v = A 1 then RunS (gul := gul) w s o (riders o.there rs)
    else crash w

/-! ## 4. The statements -/

/-- The open soft calls of a state are well placed: the block of the bond of each is a block, its `out` (of a
call or a deferred `%mean`) is a block, the registers of its need and of the needs of its recorded requests, the
registers that those requests read, and the registers of its product (`pros`, as many as its shape `ret` has)
are below `re-gen`, and every soft label names an open call. -/
def softOK (s : GenSf TM) : Bool :=
  (TreapMap.tap s.soft).all (fun x =>
    (HoonMap.get s.g.blocks x.1).isSome &&
    (x.2.kin == 1 || (HoonMap.get s.g.blocks x.2.out).isSome) &&
    (flattenNeed x.2.ned).all (· < s.g.re) &&
    (x.2.kin != 0 || (x.2.pros.all (· < s.g.re) && x.2.pros.length == x.2.ret.size)) &&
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
    (goal : CGoalL LS) (nex : NextL LS) (subj : Noun) (f f' : Form) (rs : List Rider) (mine : Rets := Rets.one) : Eqn :=
  RunNexS (gul := gul) w s1 nex subj f (riders nex.th.there rs) ≐
  match nommA libT gul ans fuel w.trace subj nm with
  | some (Tone.zero v) => KS (gul := gul) w s0 goal v f' rs (mine := mine)
  | r => r

/-- `eqRUNSA` at the answers of the reference itself, in the text it had before the answers were a
parameter: the form that `proofs/Sound/Compile`, `proofs/Total` and `proofs/Sound/Backward` read (`proofs/Sound/Run/RunRef.lean` gives it
from `eqRUNSA`). -/
def eqRUNS (w : World σ) (code : Bell → Option Nomm) (fuel : Nat) (s0 s1 : GenSf TM) (nm : Nomm)
    (goal : CGoalL LS) (nex : NextL LS) (subj : Noun) (f f' : Form) (rs : List Rider) (gul : Noun := A 0)
    (mine : Rets := Rets.one) : Eqn :=
  RunNexS (gul := gul) w s1 nex subj f (riders nex.th.there rs) ≐
  match nommF libT gul code fuel w.trace subj nm with
  | some (Tone.zero v) => KS (gul := gul) w s0 goal v f' rs (mine := mine)
  | r => r

/-- The state can be closed under the requests: `+soft-done` does not crash on it. -/
def Closes (w : World σ) (s : GenSf TM) (rq : List Req) (mine : Rets := Rets.one) : Bool :=
  ((softRecord (rq ++ w.frames) s w.store []).bind fun x =>
    softDone (softEmit mine) TreapMap.tap x.1).isSome

end Formalization.SkaModel.RunSpec
