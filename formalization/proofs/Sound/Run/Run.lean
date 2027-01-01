import proofs.Model.Checks.Ska.RawStGenCheck
import core.Nock
import proofs.Model.Hoon.CompSetTreapKeys
import proofs.Model.Hoon.TreapList
import proofs.Model.Hoon.TreapMap
import proofs.Model.Fuel
import proofs.Model.Hoon.Axis
import proofs.Model.Hoon.Bits
import proofs.Model.Hoon.Canon
import proofs.Model.Hoon.DelBy
import proofs.Model.Hoon.MapModel
import proofs.Model.Hoon.Maps
import proofs.Model.Hoon.Mug
import proofs.Model.Hoon.Muk
import proofs.Model.Hoon.RepBy
import proofs.Model.Hoon.TapBy
import proofs.Model.Hoon.Treap
import proofs.Model.Ska.CoerceSoft
import proofs.Model.Ska.CollapseSpecSoft
import proofs.Model.Ska.CompCall
import proofs.Model.Ska.CompDirect
import proofs.Model.Ska.CompDirectM
import proofs.Model.Ska.CompLazy
import proofs.Model.Ska.CompLazyArms
import proofs.Model.Ska.CompLazyRun
import proofs.Model.Ska.CompLeap
import proofs.Model.Ska.CompModel
import proofs.Model.Ska.CompRingCall
import proofs.Model.Ska.CompRingRunH
import proofs.Model.Ska.CompRunLC
import proofs.Model.Ska.CompRunLCH
import proofs.Model.Ska.CompStraightMap
import proofs.Model.Ska.CompTop
import proofs.Model.Ska.CompUnproxy
import proofs.Model.Ska.CompUnproxyTop
import proofs.Model.Ska.Contract
import proofs.Model.Ska.FolLoop
import proofs.Model.Ska.Interp
import proofs.Model.Ska.MedeSpec
import proofs.Model.Ska.Mink
import proofs.Model.Ska.NommSem
import proofs.Model.Ska.Opt
import proofs.Model.Ska.OptAliasField
import proofs.Model.Ska.RawInvCLSpec
import proofs.Model.Ska.SccLoopSoft
import proofs.Model.Ska.SccLoopSoft2
import proofs.Model.Ska.SccLoopSoftFin
import proofs.Model.Ska.SccLoopSoftTry
import proofs.Model.Ska.Sock
import proofs.Model.Ska.SofModel
import proofs.Model.Ska.Types
import proofs.Model.Spec

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Requests and `Run` 

Definitions over the models only: this file imports `proofs/Model` and nothing else.  No theorem here.

(1) The lazy need is flat: the requests of a
need are its sure part at the target and one request per entry, and the way of an entry plays no part.  (2) A
need may hold a part `[%lax g r h t]`.  By (LAX) it is met in one of two forms, and the maker of the noun chooses.
A request therefore carries a form (which `%lax` parts come whole, by the flag register `g`, and what the
registers of the form not taken hold), and a law reads "for every form of the requests on the left there is a
form of the requests on the right". -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## 1. Requests and `Run` -/

/-- The store: a register holds a noun (`some (some v)`), poison (`some none`) or nothing. -/
abbrev Regs := TM (Option Noun)

/-- The form in which each `%lax` part `[%lax g r h t]` of a need is met.  `isWhole g`: the noun whole (`true`) or
in parts, where the noun has them (`false`).  `rest x`: what the register `x` holds when it belongs to the form
not taken.  (LAX) asks only that such a register is defined; the code that makes a `%lax` need puts 0 there
(`+lax-whole`, `+lax-parts`, law L1). -/
structure Form where
  isWhole : Nat → Bool
  rest : Nat → Noun

/-- Every `%lax` part whole, 0 in the registers of the parts. -/
def whole : Form := ⟨fun _ => true, fun _ => A 0⟩

/-- A request: on entry to block `o` the registers of `sur` receive the parts of `v`, each `%lax` part in the
form `f`. -/
structure Req where
  o : Nat
  sur : Sure LS
  v : Noun
  f : Form

/-- Every register of the list holds what `d` gives it. -/
def rests (d : Nat → Noun) (rs : List Nat) (m : Regs) : Regs := rs.foldl (fun m x => HoonMap.put m x (some (d x))) m

/-- The `%lax` part `[%lax g r h t]` met with the noun whole: `g` holds 0, `r` the noun, every register of `h`
and `t` is defined (it holds what `d` gives it). -/
def fillWhole (d : Nat → Noun) (g r : Nat) (h t : Need) (v : Noun) (m : Regs) : Regs :=
  rests d (flattenNeed h ++ flattenNeed t) (HoonMap.put (HoonMap.put m g (some (A 0))) r (some v))

/-- The registers of a need receive the parts of a noun; `none` when the noun lacks a part the need names.  A part
`[%lax g r h t]` is met as (LAX) says, in the form that `f` gives for `g`.  Whole: `fillWhole`.  In parts, for a
cell whose head and tail have the parts that `h` and `t` name: `g` holds 1, `r` is defined, `h` and `t` receive
the head and the tail.  A noun that cannot come in parts comes whole whatever `f` says, so a `%lax` part is never
the reason of a `none`. -/
def fillNeed (f : Form) : Need → Noun → Regs → Option Regs
  | Need.none, _, m => some m
  | Need.this r, v, m => some (HoonMap.put m r (some v))
  | Need.pair p q, Noun.cell a b, m => (fillNeed f p a m).bind (fillNeed f q b)
  | Need.pair _ _, Noun.atom _, _ => none
  | Need.both r h t, Noun.cell a b, m => (fillNeed f h a (HoonMap.put m r (some (Noun.cell a b)))).bind (fillNeed f t b)
  | Need.both _ _ _, Noun.atom _, _ => none
  | Need.lax g r h t, Noun.cell a b, m =>
    if f.isWhole g then some (fillWhole f.rest g r h t (Noun.cell a b) m) else
    match (fillNeed f h a (HoonMap.put (HoonMap.put m g (some (A 1))) r (some (f.rest r)))).bind (fillNeed f t b) with
    | some m' => some m'
    | Option.none => some (fillWhole f.rest g r h t (Noun.cell a b) m)
  | Need.lax g r h t, Noun.atom k, m => some (fillWhole f.rest g r h t (Noun.atom k) m)

/-- A request honoured: every axis of `lok.sur` is in the noun, and the registers of `ned.sur` receive its parts. -/
def fillReq (m : Regs) (q : Req) : Option Regs :=
  if (HoonSet.toList q.sur.lok).all (fun a => (slot? a q.v).isSome) then fillNeed q.f q.sur.ned q.v m else none

/-- The requests of the entries of a need about the noun `v` in the form `f`: one per entry, at its block.  The
way plays no part. -/
def entries (v : Noun) (laz : Lazy LS) (f : Form) : List Req := laz.ents.map fun e => ⟨e.o, e.sure, v, f⟩

/-- The requests of a need about the noun `v` at the block `o` in the form `f`: its sure part there, every entry
at its block. -/
def about (v : Noun) (o : Nat) (laz : Lazy LS) (f : Form) : List Req := ⟨o, laz.sure, v, f⟩ :: entries v laz f

variable {σ : Type}

/-- The loop over the `%rtl` ops behind a call gives back a part of the ops it was given. -/
theorem rtlLoop_length (parts : List Noun) : ∀ (bod : List Pole) (regs : Regs) (y : Regs × List Pole),
    rtlLoop parts regs bod = some y → y.2.length ≤ bod.length
  | [], regs, y, h => by simp only [rtlLoop, Option.some.injEq] at h; subst h; exact Nat.le_refl _
  | p :: bod, regs, y, h => by
    cases p
    case rtl i d =>
      simp only [rtlLoop, Option.bind_eq_some_iff] at h
      obtain ⟨v, _, h⟩ := h
      exact Nat.le_succ_of_le (rtlLoop_length parts bod _ y h)
    all_goals (simp only [rtlLoop, Option.some.injEq] at h; subst h; exact Nat.le_refl _)

theorem takeCall_length {sap : Rets} {d : Nat} {regs : Regs} {bod : List Pole} {y : Regs × List Pole}
    (h : takeCall sap d regs bod = some y) : y.2.length ≤ bod.length := by
  cases sap with
  | one => simp only [takeCall, Option.some.injEq] at h; subst h; exact Nat.le_refl _
  | pair p q =>
    simp only [takeCall, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    exact rtlLoop_length _ _ _ _ h

/-- The ops of a block body in order, as the body loop of `+eval-blob` runs them; an op that does not return
`[%0 ~]` ends the run.  Behind a `%cal` or `%caf` that returned, the product is taken apart by the shape that the
state has for the callee, and the `%rtl` ops right behind receive the parts (`takeCall`); the loop goes on behind
them.  For every other op this is the next op (`runOps_cons` of `proofs/Sound/Run/RunParts.lean` has the one
equation for all ops, by `takeParts`). -/
def runOps (O : Oracle σ) (scry : Noun) : σ → Regs → Trace → List Pole → Option (Tone × Regs × Trace × σ)
  | st, regs, tr, [] => some (Tone.zero (A 0), regs, tr, st)
  | st, regs, tr, p :: rest =>
    (execPole libT O scry st p regs tr).bind fun (ton, regs', tr', st') =>
      match ton with
      | Tone.zero _ =>
        (match p with
        | Pole.cal a _ d =>
          (takeCall ((O.rets st' a).getD Rets.one) d regs' rest).attach.bind fun y =>
            runOps O scry st' y.1.1 tr' y.1.2
        | Pole.caf a _ d _ =>
          (takeCall ((O.rets st' a).getD Rets.one) d regs' rest).attach.bind fun y =>
            runOps O scry st' y.1.1 tr' y.1.2
        | _ => runOps O scry st' regs' tr' rest)
      | _ => some (ton, regs', tr', st')
termination_by _ _ _ l => l.length
decreasing_by
  all_goals simp_wf
  · exact Nat.lt_succ_of_le (takeCall_length y.2)
  · exact Nat.lt_succ_of_le (takeCall_length y.2)

/-- The open code `bl` from the jump `j`, as `+eval-blob` (`execBlob` of `proofs/Model/Ska/Interp.lean`), except that
on entry to a block, after its parameters, the requests at that block are honoured, and one that cannot be is a crash
with the trace there.  `none` is stuck: a read of poison or of a register without a value. -/
def runFrom (O : Oracle σ) (bl : TM Blob) (rq : List Req) (scry : Noun) (st : σ) (regs : Regs)
    (trace : Trace) (j : Jmp) : Option (Tone × σ) :=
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
        | Termin.dox v n => (v.mapM (read · regs)) >>= fun vs => (n.box vs) >>= fun w => some (Tone.zero w, st)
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

/-- A request at a soft label (a key of `sofp.gen`) is not honoured by the run: it is recorded as `+kern` records
it at a soft entry (`kernGateS`: `+soft-look`, `+sure-require-look`, `+soft-ask` through a proxy made for the block
of the call, `+soft-end`), from a fresh register `x` that holds its noun.  Gives the state, the requests left, and
the store with every such `x`. -/
def softRecord : List Req → GenSf TM → Regs → List Req → Option (GenSf TM × List Req × Regs)
  | [], s, store, acc => some (s, acc.reverse, store)
  | q :: rest, s, store, acc =>
    if (HoonMap.get s.sofp q.o).isNone then softRecord rest s store (q :: acc) else
    match (do let x ← liftS re; kernGateS x q.o q.o q.sur; pure x : CMS TM Nat) s with
    | Option.none => Option.none
    | some (x, s1) => softRecord rest s1 (HoonMap.put store x (some q.v)) acc

/-- **`Run g t (requests)`**: the outcome of the open code of the state from the jump `t` under the requests `rq`
and those of the other frames.  The state is first closed as `+soft-done` will close it (`softRecord`, then
`softDone (softEmit mine)`); the open code is `unpM`, the blocks with every proxy read as its `def` in `cond`. -/
def Run (w : World σ) (s : GenSf TM) (t : Jmp) (rq : List Req) (gul : Noun := A 0) (mine : Rets := Rets.one) :
    Option Tone :=
  (softRecord (rq ++ w.frames) s w.store []).bind fun (s1, rq1, store1) =>
    (softDone (softEmit mine) TreapMap.tap s1).bind fun g1 =>
      (runFrom w.O (unpM g1) rq1 gul w.st store1 w.trace t).map (·.1)

/-! ## 2. Shared notions of the laws -/

/-- An equation between two outcomes. -/
structure Eqn where
  lhs : Option Tone
  rhs : Option Tone

infix:25 " ≐ " => Eqn.mk

/-- The equation holds. -/
def Eqn.holds (e : Eqn) : Prop := e.lhs = e.rhs

/-- A mean frame without its content: `+mink` keeps the trap where the code keeps a constant, or the bell of the
arm with its arguments (law 27 says which).  The coarse blurring function: both functions of the coarse instance
of `BlurAt` (`blurCoarse`). -/
def blurFrame (f : Frame) : Frame :=
  if f.1 = Tag.mean ∨ f.1 = Tag.meaf ∨ f.1 = Tag.meac then (Tag.mean, A 0) else f

/-- **The blurring functions of the law** (the class of (b2)).  `bfT`: what the law may read of a frame of a trace
REGISTER (the trace an op runs at; two traces alike under it are not told apart by the oracle nor by the set `G`).
`bfO`: what the law says of a frame of an OUTCOME (the trace of a crash).  `G`: the traces at which the oracle is
asked to be right.

A file that declares `variable {blQ : Type} {blT : Frame → blQ} {blO : Frame → Frame} {blG : Trace → Prop}
[BlurAt blT blO blG]` states its laws at every instance.  A file without that line reads `blur`, `sameAnswer`,
`Eqn.blur`, `OracleAtA`, `WOld`, `RunEqA` at the one global instance, the coarse one (`blurCoarse`): the text and
the meaning they had before the class. -/
class BlurAt {Q : outParam Type} (bfT : outParam (Frame → Q)) (bfO : outParam (Frame → Frame))
    (G : outParam (Trace → Prop)) : Prop where
  /-- frames alike as frames of a trace register are alike as frames of an outcome -/
  law : ∀ a b, bfT a = bfT b → bfO a = bfO b
  /-- a frame that the reference pushes keeps the set (`Stands.push_stop`) -/
  push : ∀ tag d t, stopTag tag = true → G t → G ((tag, d) :: t)
  /-- the set does not tell apart two traces alike as trace registers (`Stands.of_same`) -/
  same : ∀ t t', t.map bfT = t'.map bfT → (G t ↔ G t')
  /-- a trace of the set has its tail in the set (a pop; used by `Stands.tail`) -/
  tail : ∀ f t, G (f :: t) → G t

/-- **The coarse instance**, the one global instance: both functions are `blurFrame`, every trace is in the set.
The law at this instance is the law as it was before the class. -/
instance blurCoarse : BlurAt blurFrame blurFrame (fun _ => True) :=
  ⟨fun _ _ h => h, fun _ _ _ _ _ => trivial, fun _ _ _ => Iff.rfl, fun _ _ _ => trivial⟩

/-- An outcome with the frames of a crash trace blurred by `bfO` (the explicit form of `blur`). -/
def blurO (bfO : Frame → Frame) : Option Tone → Option Tone
  | some (Tone.two t) => some (Tone.two (t.map bfO))
  | r => r

section blurAt
variable {blQ : Type} {blT : Frame → blQ} {blO : Frame → Frame} {blG : Trace → Prop}

/-- What the law reads of a frame of a trace register, at the instance of the section. -/
@[reducible] def blurT [BlurAt blT blO blG] : Frame → blQ := blT

/-- What the law says of a frame of an outcome, at the instance of the section. -/
@[reducible] def blurF [BlurAt blT blO blG] : Frame → Frame := blO

/-- The traces at which the oracle is asked to be right, at the instance of the section. -/
@[reducible] def traceG [BlurAt blT blO blG] : Trace → Prop := blG

/-- An outcome with the frames of a crash trace blurred (`bfO` of the instance of the section; at the coarse
instance: the mean frames without their content). -/
def blur [BlurAt blT blO blG] : Option Tone → Option Tone
  | some (Tone.two t) => some (Tone.two (t.map blO))
  | r => r

theorem blur_eq_blurO [BlurAt blT blO blG] : (blur : Option Tone → Option Tone) = blurO blO := by
  funext r
  cases r with
  | none => rfl
  | some t => cases t <;> rfl

/-- The law on traces: alike as trace registers, alike as outcomes. -/
theorem BlurAt.lawT (I : BlurAt blT blO blG) : ∀ {t t' : Trace}, t.map blT = t'.map blT → t.map blO = t'.map blO
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: t, b :: t', h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨I.law a b h.1, BlurAt.lawT I h.2⟩

/-- **The frame of a `%mean` keeps the set**: the code's frame `fr`, alike as a frame of a trace register to the
frame `[%mean trap]` of the reference, pushed on a trace alike to a trace of the set. -/
theorem BlurAt.pushMean (I : BlurAt blT blO blG) {fr : Frame} {trap : Noun} {t t' : Trace}
    (hf : blT fr = blT (Tag.mean, trap)) (ht : t.map blT = t'.map blT) (hG : blG t') :
    blG (fr :: t) ∧ (fr :: t).map blT = ((Tag.mean, trap) :: t').map blT := by
  have e : (fr :: t).map blT = ((Tag.mean, trap) :: t').map blT := by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨hf, ht⟩
  exact ⟨(I.same _ _ e).2 (I.push Tag.mean trap t' rfl hG), e⟩

end blurAt

variable {blQ : Type} {blT : Frame → blQ} {blO : Frame → Frame} {blG : Trace → Prop} [BlurAt blT blO blG]

/-- The frame of a `%mean` pushed on the trace of the section's set: the code's frame is alike to the frame of the
reference. -/
theorem traceG_mean {fr : Frame} {trap : Noun} {t : Trace} (hf : blurT fr = blurT (Tag.mean, trap))
    (hG : traceG t) : traceG (fr :: t) :=
  (BlurAt.pushMean ‹BlurAt blT blO blG› hf rfl hG).1

/-- A frame with a stop tag pushed on a trace of the section's set. -/
theorem traceG_stop {tag : Nat} {d : Noun} {t : Trace} (hs : stopTag tag = true) (hG : traceG t) :
    traceG ((tag, d) :: t) :=
  BlurAt.push (bfT := blT) (bfO := blO) tag d t hs hG

/-- Alike as trace registers, alike as outcomes (the class law on traces, at the instance of the section). -/
theorem blurF_of_blurT {t t' : Trace} (h : t.map blurT = t'.map blurT) : t.map blurF = t'.map blurF :=
  BlurAt.lawT ‹BlurAt blT blO blG› h

/-- The equation up to the content of mean frames. -/
def Eqn.blur (e : Eqn) : Eqn := ⟨RunSpec.blur e.lhs, RunSpec.blur e.rhs⟩

/-- No soft call is open in the state. -/
def softFree (s : GenSf TM) : Bool := (TreapMap.tap s.soft).isEmpty

/-- Two nouns have the same parts at a need (and are the same atom where the need asks for a cell; at a `%both` the
same noun: its whole is a register of the need). -/
def sameOn : NeedOrd → Noun → Noun → Bool
  | NeedOrd.none, _, _ => true
  | NeedOrd.this, x, y => x == y
  | NeedOrd.pair p q, Noun.cell a b, Noun.cell c d => sameOn p a c && sameOn q b d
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
def RunNex (w : World σ) (s : GenSf TM) (nex : NextL LS) (v : Noun) (f : Form) (more : List Req := []) (gul : Noun := A 0) :
    Option Tone :=
  Run (gul := gul) w s nex.th (about v nex.th.there nex.laz f ++ more)

/-- A crash with the trace that the run started with. -/
def crash (w : World σ) : Option Tone := some (Tone.two w.trace)

/-- The registers that a need names, at any depth. -/
def lazyRegs (l : Lazy LS) : List Nat := (about (A 0) 0 l whole).flatMap fun q => flattenNeed q.sur.ned

/-- The world is old for the state `s`: the store gives values only below `re-gen`, and every request of another
frame is at a block below `bo-gen`, on registers below `re-gen` that no need of `ls` names. -/
def World.old (w : World σ) (s : GenSf TM) (ls : List (Lazy LS)) : Bool :=
  (TreapMap.tap w.store).all (fun e => e.1 < s.g.re) &&
  w.frames.all fun q => q.o < s.g.bo &&
    (flattenNeed q.sur.ned).all fun r => r < s.g.re && ls.all fun l => !(lazyRegs l).contains r

/-- Inside a `%lax` part there is no pair and no `%both`: the parts of a `%lax` are `%none`, `%this` or `%lax`
(`i`: inside one).  `+lax-ord` makes no other shape, and no arm puts a pair into one: a noun that comes whole or
in parts is never taken apart further than its flag says. -/
def laxIn : Bool → Need → Bool
  | _, Need.none => true
  | _, Need.this _ => true
  | i, Need.pair p q => !i && laxIn false p && laxIn false q
  | i, Need.both _ h t => !i && laxIn false h && laxIn false t
  | _, Need.lax _ _ h t => laxIn true h && laxIn true t

/-- Every need of the lazy need has its `%lax` parts so. -/
def laxOK (l : Lazy LS) : Bool := laxIn false l.sure.ned && l.ents.all fun e => laxIn false e.sure.ned

/-- No place of the need holds a `%pair` of two `%none`s (`+cons-need` never makes one). -/
def NoPNN : Need → Prop
  | Need.pair p q => ¬(p = Need.none ∧ q = Need.none) ∧ NoPNN p ∧ NoPNN q
  | Need.both _ h t => NoPNN h ∧ NoPNN t
  | Need.lax _ _ h t => NoPNN h ∧ NoPNN t
  | _ => True

/-- No entry of the need holds a `%pair` of two `%none`s. -/
def NormE (l : Lazy LS) : Prop := ∀ q ∈ entries (A 0) l whole, NoPNN q.sur.ned

/-- No request of the need holds a `%pair` of two `%none`s: the sure part and every entry. -/
def NormA (l : Lazy LS) : Prop := NoPNN l.sure.ned ∧ NormE l

/-- The `%both` half of the normal form of a need: no `%both` of two `%none`s, at any depth.  With `NoPNN` it is
`NormT` of `proofs/Sound/Run/RunSoftRet.lean` (`normT_iff`). -/
def NoBNN : Need → Prop
  | Need.pair p q => NoBNN p ∧ NoBNN q
  | Need.both _ h t => ¬(h = Need.none ∧ t = Need.none) ∧ NoBNN h ∧ NoBNN t
  | Need.lax _ _ h t => NoBNN h ∧ NoBNN t
  | _ => True

/-- No request of the need holds a `%both` of two `%none`s: the sure part and every entry. -/
def NormB (l : Lazy LS) : Prop := NoBNN l.sure.ned ∧ ∀ e ∈ l.ents, NoBNN e.sure.ned

/-- **The normal form of a need** (the comment of `+$  need`): no `%pair` of two `%none`s and no `%both` of two
`%none`s, at any depth. -/
def NormT : Need → Prop
  | Need.pair p q => ¬(p = Need.none ∧ q = Need.none) ∧ NormT p ∧ NormT q
  | Need.both _ h t => ¬(h = Need.none ∧ t = Need.none) ∧ NormT h ∧ NormT t
  | Need.lax _ _ h t => NormT h ∧ NormT t
  | _ => True

/-- The normal form is its two halves: `NoPNN` (no `%pair` of two `%none`s) and `NoBNN` (no `%both` of two). -/
theorem normT_iff : ∀ n : Need, NormT n ↔ NoPNN n ∧ NoBNN n
  | Need.none => by simp [NormT, NoPNN, NoBNN]
  | Need.this _ => by simp [NormT, NoPNN, NoBNN]
  | Need.pair p q => by
    simp only [NormT, NoPNN, NoBNN, normT_iff p, normT_iff q]
    constructor
    · rintro ⟨h, ⟨a, b⟩, c, d⟩; exact ⟨⟨h, a, c⟩, b, d⟩
    · rintro ⟨⟨h, a, c⟩, b, d⟩; exact ⟨h, ⟨a, b⟩, c, d⟩
  | Need.both _ p q => by
    simp only [NormT, NoPNN, NoBNN, normT_iff p, normT_iff q]
    constructor
    · rintro ⟨h, ⟨a, b⟩, c, d⟩; exact ⟨⟨a, c⟩, h, b, d⟩
    · rintro ⟨⟨a, c⟩, h, b, d⟩; exact ⟨h, ⟨a, b⟩, c, d⟩
  | Need.lax _ _ p q => by
    simp only [NormT, NoPNN, NoBNN, normT_iff p, normT_iff q]
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨a, c⟩, b, d⟩
    · rintro ⟨⟨a, c⟩, b, d⟩; exact ⟨⟨a, b⟩, c, d⟩

/-- (TAG): no two entries of the need are at the same block. -/
def KeysOK (l : Lazy LS) : Prop := ((entries (A 0) l whole).map (·.o)).Nodup

/-- The counters of the state are above everything in it and in the needs `ls`: every label is below `bo-gen`,
every register that a block defines or takes as a parameter, every proxy, and every register of `ls` is below
`re-gen`, and every block that `ls` names exists.  The `%lax` parts of `ls` are as `laxIn` says. -/
def stateOK (s : GenSf TM) (ls : List (Lazy LS)) : Bool :=
  (TreapMap.tap s.g.blocks).all (fun e => e.1 < s.g.bo && (e.2.par ++ Opt.blockDefs e.2).all (· < s.g.re)) &&
  (TreapMap.tap s.g.cond).all (fun e => e.1 < s.g.re && e.2.1 < s.g.re) &&
  ls.all fun l => laxOK l && (lazyRegs l).all (· < s.g.re) &&
    (entries (A 0) l whole).all fun q => (HoonMap.get s.g.blocks q.o).isSome

/-- The premises that every law shares: `stateOK` and `World.old`. -/
def World.ok (w : World σ) (s : GenSf TM) (ls : List (Lazy LS)) : Bool := stateOK s ls && w.old s ls

/-- The request of `sur` can be honoured for every noun: it names no part and looks at none. -/
def crashFree (sur : Sure LS) : Bool :=
  (match sur.ned with | Need.none => true | Need.this _ => true | _ => false) &&
  (HoonSet.toList sur.lok).all (· == 1)

/-- The noun has every part that the request of `sur` names. -/
def hasParts (sur : Sure LS) (v : Noun) : Bool := (fillReq HoonMap.empty ⟨0, sur, v, whole⟩).isSome

/-- A need may ride on the run of `nm`: its sure part cannot crash, or `+hinted` is false of `nm`. -/
def rides (cod : Bell → Option Bool) (nm : Nomm) (l : Lazy LS) : Bool :=
  crashFree l.sure || hinted cod nm == some false

/-- A need about the noun `v` may ride on the run of `nm`: `v` has every part that its sure part names, or
`+hinted` is false of `nm`. -/
def ridesOn (cod : Bell → Option Bool) (nm : Nomm) (l : Lazy LS) (v : Noun) : Bool :=
  hasParts l.sure v || hinted cod nm == some false

/-- A rider: a need, the noun that it is about, and the form of its requests. -/
abbrev Rider := Lazy LS × Noun × Form

/-- The requests of the riders at the block `t`, each about its own noun in its own form. -/
def riders (t : Nat) (rs : List Rider) : List Req := rs.flatMap fun r => about r.2.1 t r.1 r.2.2

/-- **What `%done` does with the product `v`** of a function that returns in the shape `mine` (`mine.gen`; `~` for a
function of its whole subject): `v` is returned.  Where the shape has a pair, the parts of `v` go to the registers
of `%dox` (`+done-next`), so a `v` that lacks a pair of the shape is a crash with the trace there.  That the product
of the function has the pairs of its shape is the theorem about the shapes (`RetsSound`, `proofs/Sound/Rets`). -/
def doneK (w : World σ) (mine : Rets) (v : Noun) : Option Tone :=
  match mine with
  | Rets.one => some (Tone.zero v)
  | Rets.pair p q => if ((Rets.pair p q).parts v).isSome then some (Tone.zero v) else crash w

/-- `K g G v`: what the goal does with the product `v` in the state `s`, its need met in the form `f`, the riders
at its target. -/
def K (w : World σ) (s : GenSf TM) (goal : CGoalL LS) (v : Noun) (f : Form) (rs : List Rider := []) (gul : Noun := A 0)
    (mine : Rets := Rets.one) : Option Tone :=
  match goal with
  | CGoalL.next laz th => Run (gul := gul) w s th (about v th.there laz f ++ riders th.there rs)
  | CGoalL.done => doneK w mine v
  | CGoalL.pick z o =>
    if v = A 0 then Run (gul := gul) w s z (riders z.there rs) else if v = A 1 then Run (gul := gul) w s o (riders o.there rs) else crash w

/-- The needs of a goal. -/
def goalNeeds : CGoalL LS → List (Lazy LS)
  | CGoalL.next laz _ => [laz]
  | _ => []

end Formalization.SkaModel.RunSpec
