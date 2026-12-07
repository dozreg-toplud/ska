import checks.Sweep
import checks.Ska.SccLoopHintSoftCheck

/-! # The lazy need of every `%next` goal of the run: labels and registers (track W24, TEST ONLY)

`Comp.ReqTop` at `+collapse-lazy-atom` (`collapseGateS`) passes the goal's register `r` without a
proxy at every node of the goal's lazy need whose label is the block `o` it works in (`th.there`
in the `%this` / `%none` branches).  Two facts of the goals would settle it: (a) no fork or bond
entry of the goal's lazy need, at any depth, has the label `th.there`; (b) the registers of
distinct nodes (sure needs) of one lazy need are distinct, and, stronger, (b') no register occurs
twice in the whole lazy need.

Executed at EVERY goal the `%done` run hands to `+run` (`runG`: `runLCS2` with a test `P` of the
environment, formula, goal and state at the start of every case and `Q` of its answer at the end,
`none` where one fails; the runs of `+call` and of
the `%6` branches through `callLS` / `sixNextLCS` with `runG` as their runs), at the 501 records of
`DoneFinCheck.lean` (the registered corpus: `SccLoopHintRegCheck.lean`, 257, and
`SccLoopHintSoftCheck.lean`, 171 + 55 + 18).  A record FAILS a fact where `runG` at that fact does
not answer although `runG` at `true` does.  The non-vacuity counts are the records where some goal
is a witness (`runG` at "not a witness" fails).

Also executed, the facts that a run invariant for (a) or for "the goal's target is no soft key"
would need: (K) no target of a goal (`GoalT`) is a key of `soft.gen` at the start of the run; the
label a run returns is no key at its end; it is new (at least the label counter at the start) or
one of the goal's targets (`EntNI` without `BG`); (F2) a run of a formula that `hinted` calls
hinted returns a new label.  Why (a) needs (F2): `+past` makes `[%next [*sure ~ [[o ...] ...]] ~ o]`,
a bond entry AT the goal's own target `o`; in the cons case (`hed` with `+past` at `q`, then `p`
at `[nexh.laz, nex2.th]`) and in `%10` (`nexR.laz` with `nexDon.th`) that entry meets the label
the run of the hinted formula returned, which is `o` itself if the run returns its target.
(F2) is NOT a fact of the model in general: at `n11d tag h q` with `tag` not dynamic and
`safeNomm h` the run returns the run of `q`, while `hinted` counts `h` (`h := mean (n1 _) b (n1 _)
body k` is safe and hinted; `q := n0 1` returns its target).  The corpus has no such shape.  What
holds there in general is weaker: `+past` / `+lazy-bound` put a `*sure` (`[%none ~]`) at the root
of the lazy need they return, so an entry at `th.there` comes with a root that asks nothing.

Track W25: (a-w), the field `NOK.nt` ("an entry at `th.there` only under a root `[%none ~]`"),
executed at every goal and every answer of a run.

Result: NOTHING FAILS, at the 501 records (`fails` below, per test). -/

namespace Formalization.SkaModel.SccLoop.GoalRegCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.RealCheck
open Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.Compiler (TreapMap)
open Formalization.Hoon (mugF)
open Lazy

abbrev M := TreapMap mugF

/-- the input test of a run: the environment, the formula, the goal, the state -/
abbrev PreT := CallEnv → Nomm → CGoalL LS → GenSf M → Bool
/-- the output test of a run: also the answer and the end state -/
abbrev PostT := CallEnv → Nomm → CGoalL LS → GenSf M → NextL LS → GenSf M → Bool

/-- `k` where `P` holds at the start, and its answer where `Q` holds at the end; else `none` -/
def chk (P : PreT) (Q : PostT) (env : CallEnv) (nom : Nomm) (goal : CGoalL LS)
    (k : CMS M (NextL LS)) : CMS M (NextL LS) :=
  fun st => if P env nom goal st then
    match k st with
    | some (nex, st') => if Q env nom goal st nex st' then some (nex, st') else Option.none
    | Option.none => Option.none
  else Option.none

/-- `runLCS2` (`Ska/SccLoopSoft2.lean`, same text) with the tests `P` (start) and `Q` (end) at every case -/
def runG (P : PreT) (Q : PostT) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Option Nomm → Nomm → CGoalL LS → List Nat → CMS M (NextL LS)
  | sup, Nomm.cons p q, goal, region => chk P Q env (Nomm.cons p q) goal do
      let goal ← (match goal with
        | CGoalL.done => do
            let r ← liftS re
            let o ← liftS (emit ⟨[], [], Termin.don r⟩)
            pure (CGoalL.next (ofSure (lazyReg r)) (jmp0 o))
        | g => pure g : CMS M (CGoalL LS))
      match goal with
      | CGoalL.pick _ _ => do
          let o ← liftS (emit ⟨[], [], Termin.bom Option.none⟩)
          let nex2 ← runG P Q env snd sup q (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
          let nex2 ← liftS (pastL env.cod nex2 p region)
          let nex1 ← runG P Q env snd sup p (CGoalL.next (ofSure Sure.bunt) nex2.th) region
          liftS (copyL nex1 nex2.laz)
      | CGoalL.next laz th => do
          let (hed, tel, o) ← liftS (splitL ⟨laz, th⟩)
          let nexh ← liftS (pastL env.cod ⟨hed, jmp0 o⟩ q region)
          let nex2 ← runG P Q env snd sup q (CGoalL.next tel nexh.th) region
          let nex2 ← liftS (pastL env.cod nex2 p region)
          let nex1 ← runG P Q env snd sup p (CGoalL.next nexh.laz nex2.th) region
          liftS (copyL nex1 nex2.laz)
      | CGoalL.done => fun _ => Option.none
  | sup, Nomm.n0 ax, goal, region => chk P Q env (Nomm.n0 ax) goal (liftS (runLC env sup (Nomm.n0 ax) goal region))
  | sup, Nomm.n1 k, goal, region => chk P Q env (Nomm.n1 k) goal <|
      match goal with
      | CGoalL.next laz th => do
          let o ← medeLS th k laz
          pure ⟨ofSure Sure.bunt, jmp0 o⟩
      | g => liftS (runLC env sup (Nomm.n1 k) g region)
  | sup, Nomm.n3 p, goal, region => chk P Q env (Nomm.n3 p) goal <|
      match goal with
      | CGoalL.next laz th =>
          if noneEquivalentL laz then runG P Q env snd sup p (CGoalL.next laz th) region else do
            let a ← collapseLazyAtomLS ⟨laz, th⟩
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← liftS (forl r o)
                let r' ← liftS re
                let oc ← liftS (emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩)
                runG P Q env snd sup p (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
      | CGoalL.pick z o => do
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r z o⟩)
          runG P Q env snd sup p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
      | CGoalL.done => do
          let (o0, o1) ← liftS doneBlocks
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩)
          runG P Q env snd sup p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
  | sup, Nomm.n4 p, goal, region => chk P Q env (Nomm.n4 p) goal <|
      match goal with
      | CGoalL.done => do
          let pro ← liftS re
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩)
          runG P Q env snd sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
      | CGoalL.pick z o => do
          let pro ← liftS re
          let arg ← liftS re
          let o' ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩)
          runG P Q env snd sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
      | CGoalL.next laz th => do
          let a ← collapseLazyAtomLS ⟨laz, th⟩
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← liftS re
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CMS M (Nat × Nat))
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩)
          runG P Q env snd sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
  | sup, Nomm.n5 p q, goal, region => chk P Q env (Nomm.n5 p q) goal do
      let rp ← liftS re
      let rq ← liftS re
      let o ← (match goal with
        | CGoalL.pick z o => liftS (emit ⟨[], [], Termin.eqq rp rq z o⟩)
        | CGoalL.done => do
            let (o0, o1) ← liftS doneBlocks
            liftS (emit ⟨[], [], Termin.eqq rp rq (jmp0 o0) (jmp0 o1)⟩)
        | CGoalL.next laz th => do
            let a ← collapseLazyAtomLS ⟨laz, th⟩
            match a with
            | Option.none =>
                if th.args = [] then liftS (emit ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩)
                else fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← liftS (forl r o)
                liftS (emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩) : CMS M Nat)
      let nexq ← runG P Q env snd sup q (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← liftS (pastL env.cod nexq p region)
      let nexp ← runG P Q env snd sup p (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      liftS (copyL nexp nexq.laz)
  | sup, Nomm.n6 p q r, goal, region => chk P Q env (Nomm.n6 p q r) goal <|
      match goal with
      | CGoalL.next laz th => sixNextLCS env.cod snd (runG P Q env snd sup p) (runG P Q env snd sup q)
          (runG P Q env snd sup r) p q r 3 laz th region
      | _ => do
          let nex1 ← runG P Q env snd sup r goal region
          let nex0 ← runG P Q env snd sup q goal region
          let yes ← liftS (emit ⟨[], [], Termin.hop nex0.th⟩)
          let nuh ← liftS (emit ⟨[], [], Termin.hop nex1.th⟩)
          liftS (setTag yes region)
          liftS (setTag nuh region)
          if nex0.th.args ≠ [] then fun _ => Option.none else
          if nex1.th.args ≠ [] then fun _ => Option.none else
          let lazy ← liftS (liftO (pastFork env.cod (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p))
          let nexCond ← runG P Q env snd sup p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
          withSoft fun sf => if !(lazyBig (softLess sf lazy)) then liftS (copyL nexCond lazy) else do
            let o ← liftS (emit ⟨[], [], Termin.hop nexCond.th⟩)
            let lazy ← lazyShutS o lazy
            liftS (copyL ⟨nexCond.laz, jmp0 o⟩ lazy)
  | sup, Nomm.n7 p q, goal, region => chk P Q env (Nomm.n7 p q) goal do
      let nex ← runG P Q env snd (some p) q goal region
      runG P Q env snd sup p nex.goal region
  | sup, Nomm.n10 a v q, goal, region => chk P Q env (Nomm.n10 a v q) goal do
      let next ← liftS (simpleNextL goal)
      let (don, rec, o) ← liftS (intoL next a)
      let nexR ← liftS (pastL env.cod ⟨rec, jmp0 o⟩ v region)
      let nexDon ← runG P Q env snd sup v (CGoalL.next don nexR.th) region
      let nexDon ← liftS (pastL env.cod nexDon q region)
      let nexRec ← runG P Q env snd sup q (CGoalL.next nexR.laz nexDon.th) region
      liftS (copyL nexRec nexDon.laz)
  | sup, Nomm.n2 p q info, goal, region => chk P Q env (Nomm.n2 p q info) goal <|
      (callLS env (runG P Q env snd sup p) (runG P Q env snd sup q) p q info sup goal region)
  | sup, Nomm.n11s tag q body, goal, region => chk P Q env (Nomm.n11s tag q body) goal <|
      if !(hintStatic tag) then runG P Q env snd sup q goal region else do
      let nex ← liftS (simpleNextL goal)
      let nex ← liftS (pastIfL snd nex q region)
      let epil ← liftS (emit ⟨[], [Pole.hse tag body], Termin.hop nex.th⟩)
      let nexFol ← runG P Q env snd sup q (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol ← liftS (lazyBound nexFol region)
      let prol ← liftS (emit ⟨[], [Pole.hsp tag body], Termin.hop nexFol.th⟩)
      pure ⟨nexFol.laz, jmp0 prol⟩
  | sup, Nomm.n11d tag h q body, goal, region => chk P Q env (Nomm.n11d tag h q body) goal <|
      if !(hintDynamic tag) then do
        let nexFol ← runG P Q env snd sup q goal region
        if safeNomm h then pure nexFol else do
        let nexFol ← liftS (pastL env.cod nexFol h region)
        let nexToke ← runG P Q env snd sup h (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
        liftS (copyL nexToke nexFol.laz)
      else do
      let nex ← liftS (simpleNextL goal)
      let nex ← liftS (pastIfL snd nex q region)
      let toke ← liftS (re)
      let epil ← liftS (emit ⟨[], [Pole.hde tag toke body], Termin.hop nex.th⟩)
      let nexFol1 ← runG P Q env snd sup q (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol2 ← liftS (lazyBound nexFol1 region)
      let prol ← liftS (emit ⟨[], [Pole.hdp tag toke body], Termin.hop nexFol2.th⟩)
      let nexToke ← runG P Q env snd sup h (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
      liftS (copyL nexToke nexFol2.laz)
  | sup, Nomm.mean p b q body k, goal, region => chk P Q env (Nomm.mean p b q body k) goal <|
      let konst := meanKonst env b k
      match (match konst with | some _ => some NeedOrd.none | Option.none => env.need b) with
      | Option.none => fun _ => Option.none
      | some bNed => do
          let subNed ← liftS (needOrdAllocRegs bNed)
          let subV := flattenNeed subNed
          let nex ← liftS (simpleNextL goal)
          let nex ← liftS (pastIfL snd nex q region)
          let epil ← liftS (emit ⟨[], [match konst with
            | some n => Pole.hce n body | Option.none => Pole.hme b subV body], Termin.hop nex.th⟩)
          let nexFol1 ← runG P Q env snd sup q (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← liftS (lazyBound nexFol1 region)
          let prol ← liftS (emit ⟨[], [match konst with
            | some n => Pole.hcp n body | Option.none => Pole.hmp b subV body], Termin.hop nexFol2.th⟩)
          let nexArg0 : NextL LS := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩
          let nexArg ← (if snd p bNed then pure nexArg0 else do
            softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol2.th.there (some (epil, body))
            softBond nexArg0 region : CMS M (NextL LS))
          let nexTrap ← runG P Q env snd sup p (CGoalL.next nexArg.laz nexArg.th) region
          liftS (copyL nexTrap nexFol2.laz)
  | sup, Nomm.n12 p q, goal, region => chk P Q env (Nomm.n12 p q) goal do
      let nex ← liftS (simpleNextL goal)
      let (out, pro) ← kerfS nex
      let rPath ← liftS (re)
      let rRef ← liftS (re)
      let oSpy ← liftS (emit ⟨[], [Pole.spy rRef rPath pro], Termin.hop (jmp0 out)⟩)
      let nexPath ← runG P Q env snd sup q (CGoalL.next (ofSure (lazyReg rPath)) (jmp0 oSpy)) region
      let nexPath ← liftS (pastL env.cod nexPath p region)
      let nexRef ← runG P Q env snd sup p (CGoalL.next (ofSure (lazyReg rRef)) nexPath.th) region
      liftS (copyL nexRef nexPath.laz)

mutual
/-- the nodes of a lazy need as `+walk-lazy` visits them: (label, depth, sure need) -/
def nodes (o d : Nat) : Lazy LS → List (Nat × Nat × Sure LS)
  | Lazy.mk s f b => (o, d, s) :: (nodesF (d + 1) f ++ nodesB (d + 1) b)
def nodesF (d : Nat) : List ((Nat × Lazy LS) × (Nat × Lazy LS)) → List (Nat × Nat × Sure LS)
  | [] => []
  | ((oy, y), (on, n)) :: r => nodes oy d y ++ nodes on d n ++ nodesF d r
def nodesB (d : Nat) : List (Nat × Lazy LS) → List (Nat × Nat × Sure LS)
  | [] => []
  | (oi, i) :: r => nodes oi d i ++ nodesB d r
end

/-- the registers of a need -/
def regsB : Need → List Nat
  | Need.none => []
  | Need.this r => [r]
  | Need.pair h t => regsB h ++ regsB t
  | Need.both r h t => r :: (regsB h ++ regsB t)

def nodup (l : List Nat) : Bool := l.eraseDups.length == l.length

/-- the entries (every node but the root) of the goal's lazy need -/
def entries : CGoalL LS → List (Nat × Nat × Sure LS)
  | CGoalL.next laz th => (nodes th.there 0 laz).tail
  | _ => []

/-- (a) no entry has the label `th.there` -/
def factA : CGoalL LS → Bool
  | CGoalL.next laz th => (entries (CGoalL.next laz th)).all fun e => e.1 != th.there
  | _ => true

/-- (b) the register sets of distinct nodes are disjoint -/
def factB : CGoalL LS → Bool
  | CGoalL.next laz th =>
    let rs := (nodes th.there 0 laz).map fun e => regsB e.2.2.ned
    let rec go : List (List Nat) → Bool
      | [] => true
      | x :: r => r.all (fun y => x.all fun a => !y.contains a) && go r
    go rs
  | _ => true

/-- (b') no register occurs twice in the whole lazy need -/
def factB' : CGoalL LS → Bool
  | CGoalL.next laz th => nodup ((nodes th.there 0 laz).flatMap fun e => regsB e.2.2.ned)
  | _ => true

/-- a collapse site: `%3` / `%4` / `%5` on a `%next` goal not none-equivalent -/
def collapseAt : Nomm → CGoalL LS → Bool
  | Nomm.n3 _, CGoalL.next laz _ => !noneEquivalentL laz
  | Nomm.n4 _, CGoalL.next laz _ => !noneEquivalentL laz
  | Nomm.n5 _ _, CGoalL.next laz _ => !noneEquivalentL laz
  | _, _ => false

/-- the targets of a goal (`GoalT`) -/
def targets : CGoalL LS → List Nat
  | CGoalL.next _ th => [th.there]
  | CGoalL.pick z o => [z.there, o.there]
  | CGoalL.done => []

def hin (env : CallEnv) (n : Nomm) : Bool := hinted env.cod n == some true

def twoRegs : CGoalL LS → Bool
  | CGoalL.next laz th => ((nodes th.there 0 laz).filter fun e => !(regsB e.2.2.ned).isEmpty).length ≥ 2
  | _ => false

/-- (a-w), the field `NOK.nt` (track W25): an entry at `th.there` only under a root `[%none ~]` -/
def factNT : CGoalL LS → Bool
  | CGoalL.next laz th =>
    !((entries (CGoalL.next laz th)).any fun e => e.1 == th.there) || laz.sure.ned == Need.none
  | _ => true

def noQ : PostT := fun _ _ _ _ _ _ => true
def noP : PreT := fun _ _ _ _ => true

/-- the tests (a record FAILS one where `runG` does not answer):
[0] true; [1] (a); [2] (b); [3] (b'); [4] not (some entry); [5] not (a collapse site with an
entry); [6] not (two nodes with registers); [7] not (a collapse site with two nodes with
registers); [8] not (an entry at depth ≥ 2);
[9] (K) no target of the goal is a soft key at the start; [10] the returned label is no soft key at
the end; [11] the returned label is new or a target; [12] (F2) a run of a hinted formula returns a
new label; [13] not (a soft key at the start of a run); [14] not (a run of a hinted formula);
[15] not (a run returns an old label); [16] not (a run of a hinted formula on a `%next` goal with
an entry); [17] not (a soft key at the start of a run whose goal target is ... at a collapse site);
[18] (a-w) at every goal; [19] (a-w) at every answer; [20] not (an answer with an entry);
[21] not (an answer with an entry at its own target) -/
def tests : List (PreT × PostT) :=
  [(noP, noQ),
   (fun _ _ g _ => factA g, noQ),
   (fun _ _ g _ => factB g, noQ),
   (fun _ _ g _ => factB' g, noQ),
   (fun _ _ g _ => (entries g).isEmpty, noQ),
   (fun _ n g _ => !(collapseAt n g && !(entries g).isEmpty), noQ),
   (fun _ _ g _ => !twoRegs g, noQ),
   (fun _ n g _ => !(collapseAt n g && twoRegs g), noQ),
   (fun _ _ g _ => (entries g).all fun e => e.2.1 < 2, noQ),
   (fun _ _ g st => (targets g).all fun x => !st.isSoft x, noQ),
   (noP, fun _ _ _ _ nex st' => !st'.isSoft nex.th.there),
   (noP, fun _ _ g st nex _ => decide (st.g.bo ≤ nex.th.there) || (targets g).contains nex.th.there),
   (noP, fun env n _ st nex _ => !hin env n || decide (st.g.bo ≤ nex.th.there)),
   (fun _ _ _ st => (TreapMap.rap st.soft).isEmpty, noQ),
   (fun env n _ _ => !hin env n, noQ),
   (noP, fun _ _ _ st nex _ => decide (st.g.bo ≤ nex.th.there)),
   (fun env n g _ => !(hin env n && !(entries g).isEmpty), noQ),
   (fun _ n g st => !(collapseAt n g && !(TreapMap.rap st.soft).isEmpty), noQ),
   (fun _ _ g _ => factNT g, noQ),
   (noP, fun _ _ _ _ nex _ => factNT (CGoalL.next nex.laz nex.th)),
   (noP, fun _ _ _ _ nex _ => (entries (CGoalL.next nex.laz nex.th)).isEmpty),
   (noP, fun _ _ _ _ nex _ => factA (CGoalL.next nex.laz nex.th))]

/-- whether `runG` at each test answers at the record -/
def runsAt (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : List Bool :=
  match decode r with
  | Option.none => []
  | some d => tests.map fun (P, Q) =>
      (runG P Q (env r d) snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0)).isSome

/-- per test, the records where `runG` does not answer (the first: the plain run); `sl`: the records of each
set taken (all by default; the guard below keeps `Sweep.stride 8`, the full sweep is in
`tools/sweeps/GoalRegCheck.lean`, track T5, 2026-12-07, last run: all same) -/
def fails (sl : List HintRegData.RegRec → List HintRegData.RegRec := id) : List Nat :=
  let rs := ((sl HintRegCheck.regs).map fun g => runsAt (HintRegCheck.envG g) HintRegCheck.snd g.d) ++
    ((sl HintSoftCheck.regs).map fun g => runsAt (HintSoftCheck.envG g) HintSoftCheck.snd g.d) ++
    ((sl HintSoftCheck.regsM).map fun g => runsAt (HintSoftCheck.envM g) HintSoftCheck.sndM g.d) ++
    ((sl HintSoftCheck.regsO).map fun g => runsAt (HintSoftCheck.envO g) HintSoftCheck.sndO g.d)
  (List.range tests.length).map fun i => (rs.filter fun l => !(l.getD i false)).length

-- nothing fails: (a), (b), (b'), (K), the returned label off the keys, new-or-target, (F2); and the
-- witnesses: 264 records with an entry, 78 with an entry at a collapse site, 157 with two nodes with
-- registers but 0 at a collapse site, 125 with an entry at depth 2 or more, 139 with a soft key at
-- the start of a run, 485 with a run of a hinted formula, 501 with a run that returns an old label,
-- 101 with a hinted run on a goal with an entry, 69 with a collapse site and a soft key; (a-w) at
-- every goal and every answer (track W25), 421 records with an answer with an entry, none with an
-- answer with an entry at its own target ((a) holds at the answers too: (a-w) is met there vacuously,
-- its root case comes only from the `+past` / `+lazy-bound` results inside a case)
-- (on all 501: `fails == [0, 0, 0, 0, 264, 78, 157, 0, 125, 0, 0, 0, 0, 139, 485, 501, 101, 69, 0, 0, 421, 0]`)
#guard fails (Sweep.stride 8) == [0, 0, 0, 0, 40, 16, 21, 0, 16, 0, 0, 0, 0, 23, 63, 65, 11, 16, 0, 0, 55, 0]

end Formalization.SkaModel.SccLoop.GoalRegCheck
