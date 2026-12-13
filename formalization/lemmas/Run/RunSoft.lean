import lemmas.Run.Run

/-! # A candidate reading of (RUN) at a state with open soft calls (track RN1, part B2)

`Run` of `Run.lean` reads a state with open soft calls as the state that `+soft-done` would make of it: a request
at a block of a soft call is recorded as `+kern` records one (`softRecord`), and the state is closed by the model of
`+soft-emit`.  That reading takes the meaning of a request from the code that `+soft-emit` emits for it.

The candidate here gives the request a meaning of its own, and keeps the open code as it is.  A noun that is taken
apart at the block of a soft call has PLACES (`Place`): parts of it that are parts of the callee's subject, each at
an axis of that subject.  Above a place the cells are the caller's own fetches.  At the block of the bond
(`softEntry`):

1. a cell of the caller's own that is not there is a crash, with the trace there;
2. if every part is there, the registers receive them and the open code goes on to the plain call;
3. if a part is not there, every register whose part IS there receives it (`fillPart`), the blocks of the bond run
   (`runTo`), and the callee runs in its subject version on the subject that has every placed part whole at its
   place and the callee's other registers at theirs (`subjectOf`).

`RunS` is the run with that step.  `SoftEmitLaw` is what `+soft-done` should then compute: the closed state runs
as the open state does.

THE PLACES ARE READ OFF THE STATE (second round, 2026-12-13): `places s o ned` is what `+soft-cut` reads.  The
entry of the soft call at `o` has `cut`: the nodes of the callee's need that this function made itself, marked by
`+soft-mark` before a cons or an edit takes them apart.  The blocks of the bond have the moves that a merge of two
needs of one noun leaves (`softViasF`), so the registers that hold one noun are known (`softAkin`).  A register of
the callee's at the axis `a`, at the way `p` in a need, puts the noun of the need at the axis above `a` by `p`,
unless that node is in `cut` or `a` does not end in `p`: then the cell is the caller's own (`softSeat`).  A noun
can sit at SEVERAL places of the callee's subject (`(f t t)`): a part has the list.  `+soft-axis`, the inference
of the first round, is gone from the Hoon and from here.

DEFINITIONS ONLY.  No theorem here, and nothing in the proved files reads this one. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The place of a noun and the soft fill -/

/-- A place of a noun that is taken apart for a soft call: the part at the axis `own` of the noun is the part at
the axis `axe` of the callee's subject.  The cells above `own` are fetched by the caller's own code. -/
structure Place where
  own : Nat
  axe : Nat
  deriving DecidableEq, Repr

/-- A noun taken apart at the block of a soft call: the noun, the need whose registers receive its parts, and its
places. -/
structure Taken where
  v : Noun
  ned : Need
  pls : List Place

/-- The registers of a need receive the parts of a noun THAT ARE THERE.  The register of a `%both` receives its
noun whether or not the noun is a cell; a register below a noun that is not a cell receives nothing. -/
def fillPart : Need → Noun → Regs → Regs
  | Need.none, _, m => m
  | Need.this r, v, m => HoonMap.put m r (some v)
  | Need.pair p q, Noun.cell a b, m => fillPart q b (fillPart p a m)
  | Need.pair _ _, Noun.atom _, m => m
  | Need.both r h t, Noun.cell a b, m => fillPart t b (fillPart h a (HoonMap.put m r (some (Noun.cell a b))))
  | Need.both r _ _, Noun.atom a, m => HoonMap.put m r (some (Noun.atom a))

/-- The places of a need at the block of the soft call `e`, as `+soft-cut` places it (`softCutM`): a leaf with a
register of the callee's is the part at that register's axis; a cell that sits in the callee's subject with
nothing in it that the caller fetches for itself (`softSeat`, `softPart`, which read `e.cut`, `e.far` and the moves
and reads `via` of the bond's blocks) is a part at EACH of its places; a cell that went around a fork under a part
that came down whole (`alt`, `softAlts`) is tried and has NO place: it is listed with the axis 0, which is no axis
of the callee's subject; a cell that the callee reads first thing at one of its places, and any other cell, is the
caller's own and each half has its places.  `axs` is `softAxes` of the callee's need. -/
def placesOf (e : SoftCall) (axs : List (Nat × Nat)) (via : List (Nat × Nat) × List Nat) (alt : List Nat) :
    Need → Nat → List Place
  | Need.none, _ => []
  | Need.this r, own => match axs.lookup r with
    | some q => [⟨own, q⟩]
    | Option.none => []
  | Need.pair h t, own =>
    if flattenNeed (Need.pair h t) = [] then [] else
    match (softSeat axs e.cut e.far via (Need.pair h t)).bind (softPart e via.1 alt (Need.pair h t)) with
    | some (SoftKind.part qs) => qs.map fun q => ⟨own, q⟩
    | some SoftKind.try => [⟨own, 0⟩]
    | _ => placesOf e axs via alt h (2 * own) ++ placesOf e axs via alt t (2 * own + 1)
  | Need.both r h t, own =>
    match (softSeat axs e.cut e.far via (Need.both r h t)).bind (softPart e via.1 alt (Need.both r h t)) with
    | some (SoftKind.part qs) => qs.map fun q => ⟨own, q⟩
    | some SoftKind.try => [⟨own, 0⟩]
    | _ => placesOf e axs via alt h (2 * own) ++ placesOf e axs via alt t (2 * own + 1)

/-- **The places of a need at the block `o`, read off the state**: the entry of the soft call there (its need,
its `cut`, its `far`, its requests) and the moves and the other reads of the blocks of its bond (`softViasF` on
the blocks of the state). -/
def places (s : GenSf TM) (o : Nat) (ned : Need) : List Place :=
  match HoonMap.get s.soft o with
  | some e =>
    let axs := softAxes e.ned 1 []
    let via := (softViasF s.g.blocks e.last (softFuel s.g.blocks) [o] [] ([], [])).getD ([], [])
    let alt := ((e.req.mapM fun (q : Nat × Need) => softAlts e axs via q.2).getD []).flatten
    placesOf e axs via alt ned 1
  | Option.none => []

/-- The subject of the callee of a soft call, from the nouns that have a place (`tom`: axis, noun) and the store:
a placed noun whole at its place, a register of the callee's need at its own, the cons of the two halves where a
register has no value, and where the need has nothing what the callee's bell knows (`+soft-cons`, line 5718). -/
def subjectOf (tom : List (Nat × Noun)) (regs : Regs) : Need → Nat → Sock → Noun
  | ned, axe, k => match tom.lookup axe with
    | some v => v
    | Option.none => match ned with
      | Need.none => (match k with
        | Sock.mk _ d => d
        | Sock.void => A 0)
      | Need.this r => (read r regs).getD (A 0)
      | Need.pair h t => Noun.cell (subjectOf tom regs h (2 * axe) (So.hed k)) (subjectOf tom regs t (2 * axe + 1) (So.tel k))
      | Need.both r h t => match read r regs with
        | some v => v
        | Option.none =>
          Noun.cell (subjectOf tom regs h (2 * axe) (So.hed k)) (subjectOf tom regs t (2 * axe + 1) (So.tel k))

/-! ## 2. The blocks of the bond, run on what is there -/

/-- The ops of a block body in order, an op that reads a register without a value doing nothing: the move of a
part that is not there leaves its target without a value. -/
def runOpsLax (O : Oracle σ) (scry : Noun) : σ → Regs → Trace → List Pole → Option (Tone × Regs × Trace × σ)
  | st, regs, tr, [] => some (Tone.zero (A 0), regs, tr, st)
  | st, regs, tr, p :: rest =>
    match execPole libT O scry st p regs tr with
    | Option.none => runOpsLax O scry st regs tr rest
    | some (Tone.zero _, regs', tr', st') => runOpsLax O scry st' regs' tr' rest
    | some (ton, regs', tr', st') => some (ton, regs', tr', st')

/-- The store on arrival at the block `stop`, from the jump `j`: the blocks of a bond and what a fork spliced into
it, up to the block `last` of the soft call (the successors that `+soft-free` follows).  `none` is stuck. -/
def runTo (O : Oracle σ) (bl : TM Blob) (stop : Nat) (scry : Noun) (st : σ) (regs : Regs) (trace : Trace)
    (j : Jmp) : Option (Regs × Trace × σ) :=
  if j.there = stop then some (regs, trace, st) else
  (HoonMap.get bl j.there) >>= fun b =>
  (evalPass j.args b.par regs) >>= fun regs1 =>
  (runOpsLax O scry st regs1 trace b.body) >>= fun (ton, regs, trace, st) =>
    match ton with
    | Tone.zero _ =>
      (match b.fin with
      | Termin.hop t => runTo O bl stop scry st regs trace t
      | Termin.clq r z o => (read r regs) >>= fun v =>
          runTo O bl stop scry st regs trace (match v with | Noun.cell _ _ => z | Noun.atom _ => o)
      | Termin.eqq l r z o => (read l regs) >>= fun x => (read r regs) >>= fun y =>
          runTo O bl stop scry st regs trace (if x = y then z else o)
      | Termin.brn r z o => (read r regs) >>= fun v =>
          if v = A 0 then runTo O bl stop scry st regs trace z
          else if v = A 1 then runTo O bl stop scry st regs trace o
          else Option.none
      | Termin.brz r z o => (read r regs) >>= fun v =>
          runTo O bl stop scry st regs trace (if v = A 0 then z else o)
      | _ => Option.none)
    | _ => Option.none
partial_fixpoint

/-! ## 3. The entry to a block -/

/-- What the entry to a block comes to. -/
inductive Entry (σ : Type) where
  /-- a crash with the trace there -/
  | crash
  /-- the block runs on this store -/
  | go (regs : Regs)
  /-- the callee of the soft call runs in its subject version on `S` -/
  | whole (e : SoftCall) (S : Noun) (regs : Regs) (trace : Trace) (st : σ)

/-- The nouns taken apart at the block `o` of the soft call `e`: those of the requests there, and those that the
state has recorded (`req`), each read from its register. -/
def takenAt (P : Nat → Need → List Place) (o : Nat) (e : SoftCall) (rq : List Req) (regs : Regs) :
    Option (List Taken) :=
  (e.req.mapM fun (src, ned) => (read src regs).map fun v => (⟨v, ned, P o ned⟩ : Taken)).map fun rec =>
    ((rq.filter (fun (q : Req) => q.o == o)).map fun (q : Req) => (⟨q.v, q.sur.ned, P o q.sur.ned⟩ : Taken)) ++ rec

/-- **The entry to the block `o`**, after its parameters.  At a block that is no soft call's, the requests are
honoured, and one that cannot be is a crash (as `runFrom`).  At the block of the bond of the soft call `e`:
a look of a request, or a cell above a place, that is not there is a crash; if every part is there the registers
receive them; else the registers receive what is there, the blocks of the bond run up to `last`, and the callee
is to run on `subjectOf`.  `none` is stuck. -/
def softEntry (O : Oracle σ) (bl : TM Blob) (soft : TM SoftCall) (P : Nat → Need → List Place) (rq : List Req)
    (scry : Noun) (st : σ) (regs1 : Regs) (trace : Trace) (o : Nat) : Option (Entry σ) :=
  match HoonMap.get soft o with
  | Option.none =>
    (match (rq.filter (·.o == o)).foldlM fillReq regs1 with
    | Option.none => some Entry.crash
    | some regs2 => some (Entry.go regs2))
  | some e =>
    (takenAt P o e rq regs1) >>= fun ts =>
    if (rq.filter (·.o == o)).any (fun q => (HoonSet.toList q.sur.lok).any (fun a => (slot? a q.v).isNone)) ||
        ts.any (fun t => t.pls.any (fun p => (slot? p.own t.v).isNone)) then some Entry.crash else
    match ts.foldlM (fun m t => fillNeed t.ned t.v m) regs1 with
    | some regs2 => some (Entry.go regs2)
    | Option.none =>
      (runTo O bl e.last scry st (ts.foldl (fun m t => fillPart t.ned t.v m) regs1) trace (jmp0 o)) >>=
        fun (regs3, trace3, st3) =>
          let tom := ts.flatMap fun t => t.pls.filterMap fun p => (slot? p.own t.v).map fun v => (p.axe, v)
          some (Entry.whole e (subjectOf tom regs3 e.ned 1 e.b.less) regs3 trace3 st3)

/-! ## 4. The run -/

/-- **The open code with the soft step.**  As `runFrom`, with `softEntry` at the entry to a block.  Where the
callee of a soft call is to run on the subject `S`, held in the register `x` that no block names: a tail call is
the callee's answer; a call puts the product in `pro` and goes on from `out`; a deferred `%mean` pushes the trap
whole, goes on from `out`, and its epilogue pops that frame. -/
def runSoft (O : Oracle σ) (bl : TM Blob) (soft : TM SoftCall) (P : Nat → Need → List Place) (x : Nat)
    (rq : List Req) (scry : Noun) (st : σ) (regs : Regs) (trace : Trace) (j : Jmp) : Option (Tone × σ) :=
  (HoonMap.get bl j.there) >>= fun b =>
  (evalPass j.args b.par regs) >>= fun regs1 =>
  (softEntry O bl soft P rq scry st regs1 trace j.there) >>= fun en =>
  match en with
  | Entry.crash => some (Tone.two trace, st)
  | Entry.whole e S regs3 trace3 st3 =>
    if e.kin = 1 then O.call st3 e.b true [S] trace3 scry
    else if e.kin = 0 then
      (execPole libT O scry st3
        (match e.key with
          | some k => Pole.csm e.b x e.pro k
          | Option.none => callOpR e.b e.rin Option.none (some x) [] e.pro)
        (HoonMap.put regs3 x (some S)) trace3) >>= fun (ton, regs4, trace4, st4) =>
        match ton with
        | Tone.zero _ => runSoft O bl soft P x rq scry st4 regs4 trace4 (jmp0 e.out)
        | _ => some (ton, st4)
    else
      match e.aux with
      | Option.none => Option.none
      | some (epil, body) =>
        (HoonMap.get bl epil) >>= fun epi =>
        (execPole libT O scry st3 (Pole.hdp Tag.mean x body) (HoonMap.put regs3 x (some S)) trace3) >>=
          fun (ton, regs4, trace4, st4) =>
            match ton with
            | Tone.zero _ =>
              runSoft O (HoonMap.put bl epil ⟨[], [Pole.hde Tag.mean x body], epi.fin⟩) soft P x rq scry st4 regs4
                trace4 (jmp0 e.out)
            | _ => some (ton, st4)
  | Entry.go regs2 =>
    (runOps O scry st regs2 trace b.body) >>= fun (ton, regs, trace, st) =>
      match ton with
      | Tone.zero _ =>
        (match b.fin with
        | Termin.lti n r z o => (read r regs) >>= fun v =>
            runSoft O bl soft P x rq scry st regs trace
              (if (match v with | Noun.atom a => decide (a < n) | _ => false) then z else o)
        | Termin.clq r z o => (read r regs) >>= fun v =>
            runSoft O bl soft P x rq scry st regs trace (match v with | Noun.cell _ _ => z | Noun.atom _ => o)
        | Termin.eqq l r z o => (read l regs) >>= fun a => (read r regs) >>= fun c =>
            runSoft O bl soft P x rq scry st regs trace (if a = c then z else o)
        | Termin.brn r z o => (read r regs) >>= fun v =>
            if v = A 0 then runSoft O bl soft P x rq scry st regs trace z
            else if v = A 1 then runSoft O bl soft P x rq scry st regs trace o
            else some (Tone.two trace, st)
        | Termin.brz r z o => (read r regs) >>= fun v =>
            runSoft O bl soft P x rq scry st regs trace (if v = A 0 then z else o)
        | Termin.hop t => runSoft O bl soft P x rq scry st regs trace t
        | Termin.jmp a v => (v.mapM (read · regs)) >>= fun vs => O.call st a false vs trace scry
        | Termin.jmf a v _ => (v.mapM (read · regs)) >>= fun vs => O.call st a false vs trace scry
        | Termin.jsp a r => (read r regs) >>= fun v => O.call st a true [v] trace scry
        | Termin.jsf a r _ => (read r regs) >>= fun v => O.call st a true [v] trace scry
        | Termin.don r => (read r regs) >>= fun v => some (Tone.zero v, st)
        | Termin.bom _ => some (Tone.two trace, st))
      | _ => some (ton, st)
partial_fixpoint

/-- **`RunS g t (requests)`**: the outcome of the open code of the state from the jump `t`, the soft calls open,
with the places `P`.  Nothing is recorded and nothing is closed: the blocks are those of the state (`unpM`), and
the register of the callee's subject is `re-gen`, which no block names. -/
def RunS (w : World σ) (s : GenSf TM) (P : Nat → Need → List Place) (t : Jmp) (rq : List Req) : Option Tone :=
  (runSoft w.O (unpM s.g) s.soft P s.g.re (rq ++ w.frames) (A 0) w.st w.store w.trace t).map (·.1)

/-- `RunS g then.nex (laz.nex @ v  and  more)`. -/
def RunNexS (w : World σ) (s : GenSf TM) (P : Nat → Need → List Place) (nex : NextL LS) (v : Noun)
    (more : List Req := []) : Option Tone :=
  RunS w s P nex.th (about v nex.th.there nex.laz ++ more)

/-! ## 5. The statements (candidates, not proved) -/

/-- The callee of an open soft call crashes at once, with the trace it is called with, on a subject that lacks a
part of what it reads first thing (`sur`, `+sure-of`): the caller may fetch such a part with a crash. -/
def SoftSure (O : Oracle σ) (s : GenSf TM) : Prop :=
  ∀ e ∈ TreapMap.tap s.soft, ∀ (st : σ) (x : Noun) (t : Trace) (gul : Noun),
    split e.2.sur x = Option.none → O.call st e.2.b true [x] t gul = some (Tone.two t, st)

/-- **(SOFT-EMIT), what `+soft-done` should compute.**  The state closed by `+soft-done` runs as the open state
does with the soft step, up to the content of mean frames, for an oracle that does not see the callee's subject
outside its need and crashes at once on what it reads first thing. -/
def SoftEmitLaw (w : World σ) (s : GenSf TM) (P : Nat → Need → List Place) (t : Jmp) (rq : List Req) : Prop :=
  SoftBlind w.O s → SoftSure w.O s → blur (Run w s t rq) = blur (RunS w s P t rq)

/-- **With no soft call open `RunS` is `Run`** (the hinge to the laws proved for states without soft calls). -/
def RunSFree (w : World σ) (s : GenSf TM) (P : Nat → Need → List Place) (t : Jmp) (rq : List Req) : Prop :=
  softFree s = true → RunS w s P t rq = Run w s t rq

/-- The conclusion of a law at a state, with `RunS` on both sides: with no soft call open the outcomes are equal,
with one open they are equal up to the content of mean frames (as `Eqn.holdsIn`). -/
def Eqn.holdsS (e : Eqn) (w : World σ) (s : GenSf TM) : Prop :=
  if softFree s then e.holds else SoftBlind w.O s → SoftSure w.O s → e.blur.holds

end Formalization.SkaModel.RunSpec
