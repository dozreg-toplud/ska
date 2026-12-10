import lemmas.Run.Model.Checks.Ska.RawStGenCheck
import lemmas.Run.Model.Checks.Ska.SectCountRun
import lemmas.Run.Model.Compiler.CompSetTreapKeys
import lemmas.Run.Model.Compiler.TreapList
import lemmas.Run.Model.Compiler.TreapMap
import lemmas.Run.Model.Fuel
import lemmas.Run.Model.Hoon.Axis
import lemmas.Run.Model.Hoon.Bits
import lemmas.Run.Model.Hoon.Canon
import lemmas.Run.Model.Hoon.DelBy
import lemmas.Run.Model.Hoon.MapModel
import lemmas.Run.Model.Hoon.Maps
import lemmas.Run.Model.Hoon.Mug
import lemmas.Run.Model.Hoon.Muk
import lemmas.Run.Model.Hoon.RepBy
import lemmas.Run.Model.Hoon.TapBy
import lemmas.Run.Model.Hoon.Treap
import lemmas.Run.Model.Ska.CoerceSoft
import lemmas.Run.Model.Ska.CollapseSpecSoft
import lemmas.Run.Model.Ska.CompCall
import lemmas.Run.Model.Ska.CompDirect
import lemmas.Run.Model.Ska.CompDirectM
import lemmas.Run.Model.Ska.CompLazy
import lemmas.Run.Model.Ska.CompLazyArms
import lemmas.Run.Model.Ska.CompLazyRun
import lemmas.Run.Model.Ska.CompLeap
import lemmas.Run.Model.Ska.CompModel
import lemmas.Run.Model.Ska.CompRingCall
import lemmas.Run.Model.Ska.CompRingRunH
import lemmas.Run.Model.Ska.CompRunLC
import lemmas.Run.Model.Ska.CompRunLCH
import lemmas.Run.Model.Ska.CompStraightMap
import lemmas.Run.Model.Ska.CompTop
import lemmas.Run.Model.Ska.CompUnproxy
import lemmas.Run.Model.Ska.CompUnproxyTop
import lemmas.Run.Model.Ska.Contract
import lemmas.Run.Model.Ska.FolLoop
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.MedeSpec
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.NommSem
import lemmas.Run.Model.Ska.Opt
import lemmas.Run.Model.Ska.OptAliasField
import lemmas.Run.Model.Ska.RawInvCLSpec
import lemmas.Run.Model.Ska.SccLoopSoft
import lemmas.Run.Model.Ska.SccLoopSoft2
import lemmas.Run.Model.Ska.SccLoopSoftFin
import lemmas.Run.Model.Ska.SccLoopSoftTry
import lemmas.Run.Model.Ska.ShapeCol
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.SofModel
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! # Requests and `Run` (SPEC-RUN section 2)

The definitions of `scratch-2026-12-10/track-sr1/SpecRun.lean`, sections 1 and 2, unchanged, over model definitions
only: this file imports `lemmas/Run/Model` (definitions moved out of the old tree by `tools/run/split.py`) and
nothing else.  No theorem here. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## 1. Requests and `Run` -/

/-- The store: a register holds a noun (`some (some v)`), poison (`some none`) or nothing. -/
abbrev Regs := TM (Option Noun)

/-- A request: on entry to block `o` the registers of `sur` receive the parts of `v`. -/
structure Req where
  o : Nat
  sur : Sure LS
  v : Noun

/-- The registers of a need receive the parts of a noun; `none` when the noun lacks a part the need names. -/
def fillNeed : Need → Noun → Regs → Option Regs
  | Need.none, _, m => some m
  | Need.this r, v, m => some (HoonMap.put m r (some v))
  | Need.pair p q, Noun.cell a b, m => (fillNeed p a m).bind (fillNeed q b)
  | Need.pair _ _, Noun.atom _, _ => none
  | Need.both r h t, Noun.cell a b, m => (fillNeed h a (HoonMap.put m r (some (Noun.cell a b)))).bind (fillNeed t b)
  | Need.both _ _ _, Noun.atom _, _ => none

/-- A request honoured: every axis of `lok.sur` is in the noun, and the registers of `ned.sur` receive its parts. -/
def fillReq (m : Regs) (q : Req) : Option Regs :=
  if (HoonSet.toList q.sur.lok).all (fun a => (slot? a q.v).isSome) then fillNeed q.sur.ned q.v m else none

mutual
/-- The requests of a need about the noun `v` at the block `o`: its sure part there, every entry at its block. -/
def about (v : Noun) : Nat → Lazy LS → List Req
  | o, mk s fk bd => ⟨o, s, v⟩ :: (aboutForks v fk ++ aboutBonds v bd)
def aboutForks (v : Noun) : List ((Nat × Lazy LS) × (Nat × Lazy LS)) → List Req
  | [] => []
  | ((oy, y), (on, n)) :: rest => about v oy y ++ about v on n ++ aboutForks v rest
def aboutBonds (v : Noun) : List (Nat × Lazy LS) → List Req
  | [] => []
  | (o, l) :: rest => about v o l ++ aboutBonds v rest
end

/-- The requests of the fork and bond entries of a need, without its sure part. -/
def entries (v : Noun) (laz : Lazy LS) : List Req := aboutForks v laz.fork ++ aboutBonds v laz.bond

variable {σ : Type}

/-- The ops of a block body in order; an op that does not return `[%0 ~]` ends the run. -/
def runOps (O : Oracle σ) (scry : Noun) : σ → Regs → Trace → List Pole → Option (Tone × Regs × Trace × σ)
  | st, regs, tr, [] => some (Tone.zero (A 0), regs, tr, st)
  | st, regs, tr, p :: rest =>
    (execPole libT O scry st p regs tr).bind fun (ton, regs', tr', st') =>
      match ton with
      | Tone.zero _ => runOps O scry st' regs' tr' rest
      | _ => some (ton, regs', tr', st')

/-- The open code `bl` from the jump `j`, as `+eval-blob` (`execBlob` of `Ska/Interp.lean`), except that on entry
to a block, after its parameters, the requests at that block are honoured, and one that cannot be is a crash with
the trace there.  `none` is stuck: a read of poison or of a register without a value. -/
def runFrom (O : Oracle σ) (bl : TM Blob) (rq : List Req) (scry : Noun) (st : σ) (regs : Regs) (trace : Trace)
    (j : Jmp) : Option (Tone × σ) :=
  (HoonMap.get bl j.there) >>= fun b =>
  (evalPass j.args b.par regs) >>= fun regs1 =>
  match (rq.filter (·.o == j.there)).foldlM fillReq regs1 with
  | Option.none => some (Tone.two trace, st)
  | some regs2 =>
    (runOps O scry st regs2 trace b.body) >>= fun (ton, regs, trace, st) =>
      match ton with
      | Tone.zero _ =>
        (match b.fin with
        | Termin.lti n r z o => (read r regs) >>= fun v =>
            runFrom O bl rq scry st regs trace (if (match v with | Noun.atom a => decide (a < n) | _ => false) then z else o)
        | Termin.clq r z o => (read r regs) >>= fun v =>
            runFrom O bl rq scry st regs trace (match v with | Noun.cell _ _ => z | Noun.atom _ => o)
        | Termin.eqq l r z o => (read l regs) >>= fun x => (read r regs) >>= fun y =>
            runFrom O bl rq scry st regs trace (if x = y then z else o)
        | Termin.brn r z o => (read r regs) >>= fun v =>
            if v = A 0 then runFrom O bl rq scry st regs trace z
            else if v = A 1 then runFrom O bl rq scry st regs trace o
            else some (Tone.two trace, st)
        | Termin.brz r z o => (read r regs) >>= fun v =>
            runFrom O bl rq scry st regs trace (if v = A 0 then z else o)
        | Termin.hop t => runFrom O bl rq scry st regs trace t
        | Termin.jmp a v => (v.mapM (read · regs)) >>= fun vs => O.call st a false vs trace scry
        | Termin.jmf a v _ => (v.mapM (read · regs)) >>= fun vs => O.call st a false vs trace scry
        | Termin.jsp a r => (read r regs) >>= fun v => O.call st a true [v] trace scry
        | Termin.jsf a r _ => (read r regs) >>= fun v => O.call st a true [v] trace scry
        | Termin.don r => (read r regs) >>= fun v => some (Tone.zero v, st)
        | Termin.bom _ => some (Tone.two trace, st))
      | _ => some (ton, st)
partial_fixpoint

/-- What a run is given besides the code and the requests: the oracle of the calls with its state, the store, and
the requests of the needs that other frames hold, and the trace that the run starts with. -/
structure World (σ : Type) where
  O : Oracle σ
  st : σ
  store : Regs
  frames : List Req
  trace : Trace := []

/-- A request at a block of a soft call is not honoured by the run: `+soft-ask` records it, from a fresh register
`x` that holds its noun.  Gives the state, the requests left, and the store with every such `x`. -/
def softRecord : List Req → GenSf TM → Regs → List Req → Option (GenSf TM × List Req × Regs)
  | [], s, store, acc => some (s, acc.reverse, store)
  | q :: rest, s, store, acc =>
    if !(s.isSoft q.o) then softRecord rest s store (q :: acc) else
    match (liftS (sureRequireLook q.sur) : CMS TM Need) s with
    | Option.none => Option.none
    | some (ned, s1) =>
      if ned = Need.none then softRecord rest s1 store acc else
      match (do let x ← liftS re; softAsk q.o x ned; pure x : CMS TM Nat) s1 with
      | Option.none => Option.none
      | some (x, s2) => softRecord rest s2 (HoonMap.put store x (some q.v)) acc

/-- **`Run g t (requests)`**: the outcome of the open code of the state from the jump `t` under the requests `rq`
and those of the other frames.  The state is first closed as `+soft-done` will close it (`softRecord`, then
`softDone softEmit`); the open code is `unpM`, the blocks with every proxy read as its `def` in `cond`. -/
def Run (w : World σ) (s : GenSf TM) (t : Jmp) (rq : List Req) : Option Tone :=
  (softRecord (rq ++ w.frames) s w.store []).bind fun (s1, rq1, store1) =>
    (softDone softEmit TreapMap.tap s1).bind fun g1 =>
      (runFrom w.O (unpM g1) rq1 (A 0) w.st store1 w.trace t).map (·.1)

/-- The same world with the register `r` holding `v`. -/
def World.holding (w : World σ) (r : Nat) (v : Noun) : World σ := { w with store := HoonMap.put w.store r (some v) }

/-! ## 2. Shared notions of the laws -/

/-- An equation between two outcomes. -/
structure Eqn where
  lhs : Option Tone
  rhs : Option Tone

infix:25 " ≐ " => Eqn.mk

/-- The equation holds. -/
def Eqn.holds (e : Eqn) : Prop := e.lhs = e.rhs

/-- A mean frame without its content: `+mink` keeps the trap where the code keeps a constant, or the bell of the
arm with its arguments (law 27 says which). -/
def blurFrame (f : Frame) : Frame :=
  if f.1 = Tag.mean ∨ f.1 = Tag.meaf ∨ f.1 = Tag.meac then (Tag.mean, A 0) else f

/-- An outcome with the mean frames of a crash trace blurred. -/
def blur : Option Tone → Option Tone
  | some (Tone.two t) => some (Tone.two (t.map blurFrame))
  | r => r

/-- The equation up to the content of mean frames. -/
def Eqn.blur (e : Eqn) : Eqn := ⟨RunSpec.blur e.lhs, RunSpec.blur e.rhs⟩

/-- No soft call is open in the state. -/
def softFree (s : GenSf TM) : Bool := (TreapMap.tap s.soft).isEmpty

/-- Two nouns have the same parts at a need (and are the same atom where the need asks for a cell). -/
def sameOn : NeedOrd → Noun → Noun → Bool
  | NeedOrd.none, _, _ => true
  | NeedOrd.this, x, y => x == y
  | NeedOrd.pair p q, Noun.cell a b, Noun.cell c d => sameOn p a c && sameOn q b d
  | NeedOrd.both p q, Noun.cell a b, Noun.cell c d => sameOn p a c && sameOn q b d
  | _, x, y => x == y

/-- Two answers of the oracle are the same up to the content of mean frames. -/
def sameAnswer (a b : Option (Tone × σ)) : Prop :=
  blur (a.map (·.1)) = blur (b.map (·.1)) ∧ a.map (·.2) = b.map (·.2)

/-- The oracle does not see the subject of an open soft call outside the need of the callee: two subjects with
the same parts at the need get the same answer, and so do the parts passed as arguments. -/
def SoftBlind (O : Oracle σ) (s : GenSf TM) : Prop :=
  ∀ e ∈ TreapMap.tap s.soft, ∀ (st : σ) (x y : Noun) (t : Trace) (gul : Noun),
    (sameOn (needToOrd e.2.ned) x y = true → sameAnswer (O.call st e.2.b true [x] t gul) (O.call st e.2.b true [y] t gul)) ∧
    (∀ vals, split (needToOrd e.2.ned) x = some vals →
      sameAnswer (O.call st e.2.b false vals t gul) (O.call st e.2.b true [x] t gul))

/-- The conclusion of a law at a state.  With no soft call open the two outcomes are equal.  With one open the
callee gets a subject built of what the requests give, so the outcomes are equal up to the content of mean
frames, for an oracle that does not see that subject outside the need. -/
def Eqn.holdsIn (e : Eqn) (w : World σ) (s : GenSf TM) : Prop :=
  if softFree s then e.holds else SoftBlind w.O s → e.blur.holds

/-- `Run g then.nex (laz.nex @ v  and  more)`. -/
def RunNex (w : World σ) (s : GenSf TM) (nex : NextL LS) (v : Noun) (more : List Req := []) : Option Tone :=
  Run w s nex.th (about v nex.th.there nex.laz ++ more)

/-- A crash with the trace that the run started with. -/
def crash (w : World σ) : Option Tone := some (Tone.two w.trace)

/-- The registers that a need names, at any depth. -/
def lazyRegs (l : Lazy LS) : List Nat := (about (A 0) 0 l).flatMap fun q => flattenNeed q.sur.ned

/-- The world is old for the state `s`: the store gives values only below `re-gen`, and every request of another
frame is at a block below `bo-gen`, on registers below `re-gen` that no need of `ls` names. -/
def World.old (w : World σ) (s : GenSf TM) (ls : List (Lazy LS)) : Bool :=
  (TreapMap.tap w.store).all (fun e => e.1 < s.g.re) &&
  w.frames.all fun q => q.o < s.g.bo &&
    (flattenNeed q.sur.ned).all fun r => r < s.g.re && ls.all fun l => !(lazyRegs l).contains r

/-- The counters of the state are above everything in it and in the needs `ls`: every label is below `bo-gen`,
every register that a block defines or takes as a parameter, every proxy, and every register of `ls` is below
`re-gen`, and every block that `ls` names exists. -/
def stateOK (s : GenSf TM) (ls : List (Lazy LS)) : Bool :=
  (TreapMap.tap s.g.blocks).all (fun e => e.1 < s.g.bo && (e.2.par ++ Opt.blockDefs e.2).all (· < s.g.re)) &&
  (TreapMap.tap s.g.cond).all (fun e => e.1 < s.g.re && e.2.1 < s.g.re) &&
  ls.all fun l => (lazyRegs l).all (· < s.g.re) &&
    (aboutForks (A 0) l.fork ++ aboutBonds (A 0) l.bond).all fun q => (HoonMap.get s.g.blocks q.o).isSome

/-- The premises that every law shares: `stateOK` and `World.old`. -/
def World.ok (w : World σ) (s : GenSf TM) (ls : List (Lazy LS)) : Bool := stateOK s ls && w.old s ls

/-- The store gives no value to a register that a block of the state defines. -/
def World.undefined (w : World σ) (s : GenSf TM) : Bool :=
  (TreapMap.tap w.store).all fun e => !(defsOf s).contains e.1

/-- The request of `sur` can be honoured for every noun: it names no part and looks at none. -/
def crashFree (sur : Sure LS) : Bool :=
  (match sur.ned with | Need.none => true | Need.this _ => true | _ => false) &&
  (HoonSet.toList sur.lok).all (· == 1)

/-- The noun has every part that the request of `sur` names. -/
def hasParts (sur : Sure LS) (v : Noun) : Bool := (fillReq HoonMap.empty ⟨0, sur, v⟩).isSome

/-- A need may ride on the run of `nm`: its sure part cannot crash, or `+hinted` is false of `nm`. -/
def rides (cod : Bell → Option Bool) (nm : Nomm) (l : Lazy LS) : Bool :=
  crashFree l.sure || hinted cod nm == some false

/-- A need about the noun `v` may ride on the run of `nm`: `v` has every part that its sure part names, or
`+hinted` is false of `nm`. -/
def ridesOn (cod : Bell → Option Bool) (nm : Nomm) (l : Lazy LS) (v : Noun) : Bool :=
  hasParts l.sure v || hinted cod nm == some false

/-- The requests of the riders at the block `t`, each about its own noun. -/
def riders (t : Nat) (rs : List (Lazy LS × Noun)) : List Req := rs.flatMap fun r => about r.2 t r.1

/-- `K g G v`: what the goal does with the product `v` in the state `s`, the riders at its target. -/
def K (w : World σ) (s : GenSf TM) (goal : CGoalL LS) (v : Noun) (rs : List (Lazy LS × Noun) := []) : Option Tone :=
  match goal with
  | CGoalL.next laz th => Run w s th (about v th.there laz ++ riders th.there rs)
  | CGoalL.done => some (Tone.zero v)
  | CGoalL.pick z o =>
    if v = A 0 then Run w s z (riders z.there rs) else if v = A 1 then Run w s o (riders o.there rs) else crash w

/-- The needs of a goal. -/
def goalNeeds : CGoalL LS → List (Lazy LS)
  | CGoalL.next laz _ => [laz]
  | _ => []

end Formalization.SkaModel.RunSpec
