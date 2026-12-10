import lemmas.Ska.CompLazyArms
import lemmas.Ska.CompLeap
import lemmas.Ska.CompTop
import lemmas.Run.Model.Ska.CompLazyRun

/-!
# `run` over lazy needs with forks and bonds

Goals and `next` over `Lazy`, the arms of `+comp` that take or return a
`next` (`+simple-next`, `+bomb`, `+split`, `+into`, `+copy`, `+past` with its
branch for a hinted nomm, `+lazy-bound`, `+mede`, `+collapse-lazy-atom`
with `+proxy`, `+kern`, `+lazy-shut`), and `runL`, the
model of `run` with the parameter `region` and the case `%6` for the goals
`%done` and `%pick`.

What is modelled of `%6`.  For `%done` and `%pick` the Hoon takes the
simpler branch with the goal itself for both branches: the no branch `r` is
compiled, then the yes branch `q`, two blocks hop to their code and are
tagged with the region, the lazy need of the subject is a fork of the two
branches' needs at those blocks, `+past-fork` binds them when the test is
hinted, the test `p` is compiled for `%pick` into the two blocks, and the
fork is copied into the test's need, or, when it is big, met before the
test by `+lazy-shut`.  For a goal `%next` (`sixNextL`) the Hoon first tries
`+leap`, and compiles the `%6` again for the rest of the goal's need, then
copies the parts it took out; then, when the goal's need has forks or bonds
that need something, either collapses the goal with `+kerf` and compiles the
`%6` again for one register, or forks the goal on the test's register
(`+fork`) and joins the branches with `+sect`; otherwise it forks the sure
need (`+fork-sure`), compiles the branches in a new region, joins them with
`+sect`, and compiles the test for `%pick`.  All of it is modelled, with
`fuel` bounding how often the case runs itself again (at most twice in a
row in the Hoon) and an empty soft map (`noSoft`, so `+soft-fork` is false).

`runL_toL` (in `CompLazyAgree.lean`): on the fragment of `CompFrag.lean`,
`runL` on a fork-free goal is `run`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## Goals -/


def CGoalL.toNoun : CGoalL S → Noun
  | pick z o => C (A 0x6b636970) (C z.toNoun o.toNoun)
  | done => C (A 0x656e6f64) (A 0)
  | next laz th => C (A 0x7478656e) (C laz.toNoun th.toNoun)



/-- A fork-free goal. -/
def CGoal.toL : CGoal S → CGoalL S
  | CGoal.pick z o => CGoalL.pick z o
  | CGoal.done => CGoalL.done
  | CGoal.next laz th => CGoalL.next (ofSure laz) th

/-- A fork-free `next`. -/
def Next.toL (n : Next S) : NextL S := ⟨ofSure n.laz, n.th⟩

theorem CGoal.toNoun_toL (g : CGoal S) : (CGoal.toL g).toNoun = g.toNoun := by
  cases g <;> simp [CGoal.toL, CGoalL.toNoun, CGoal.toNoun, toNoun_ofSure]

theorem Next.goal_toL (n : Next S) : (Next.toL n).goal = CGoal.toL n.goal := rfl

/-! ## The arms that take a `next` -/












/-! `+kern-need` is `kernNeed` of `CompTop.lean`. -/





/-! ## The arms of `%6` for a goal `%next` -/


















/-- The branch of the case `%6` for a goal `%next` that forks the goal's
lazy need on the test's register (`+fork`) and joins the branches with
`+sect`. -/
def sixNextFork [HoonMapKeys Map] (rp rq rr : CGoalL S → List Nat → CM Map (NextL S)) (p : Nomm)
    (laz : Lazy S) (th : Jmp) (region : List Nat) : CM Map (NextL S) := do
  let rCond ← re
  let (g0, g1) ← forkL ⟨laz, th⟩ rCond
  let rid ← idM
  let rb := rid :: region
  let condBefore ← getCond
  let nex1 ← rr (CGoalL.next g1.laz g1.th) rb
  let condBetween ← getCond
  let nex0 ← rq (CGoalL.next g0.laz g0.th) rb
  let (lazy, yes, nuh) ← sect nex0 nex1 g0.th.there g1.th.there rb condBefore condBetween
  let lazy ← liftO (pastFork noCode lazy p)
  let o ← emit ⟨[], [], Termin.brn rCond (jmp0 yes) (jmp0 nuh)⟩
  let lazy ← lazyShut o lazy
  let nexCond ← rp (CGoalL.next (ofSure ⟨Need.this rCond, HoonSet.empty⟩) (jmp0 o)) region
  copyL nexCond lazy

/-- The simpler branch of the case `%6` for a goal `%next`: the sure need
is forked (`+fork-sure`), the branches are compiled in a new region and
joined with `+sect`, and the test is compiled for `%pick`. -/
def sixNextSimple [HoonMapKeys Map] (rp rq rr : CGoalL S → List Nat → CM Map (NextL S)) (p : Nomm)
    (laz : Lazy S) (th : Jmp) (region : List Nat) : CM Map (NextL S) := do
  let o0 ← oo
  let o1 ← oo
  let (s0, s1) ← forkSure laz.sure th.there o0 o1
  let rid ← idM
  let rb := rid :: region
  let condBefore ← getCond
  let nex1 ← rr (CGoalL.next (ofSure s1) (jmp0 o1)) rb
  let condBetween ← getCond
  let nex0 ← rq (CGoalL.next (ofSure s0) (jmp0 o0)) rb
  let (lazy, yes, nuh) ← sect nex0 nex1 o0 o1 rb condBefore condBetween
  let lazy ← liftO (pastFork noCode lazy p)
  let nexCond ← rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
  if !(lazyBig (softLess noSoft lazy)) then copyL nexCond lazy else do
    let o ← emit ⟨[], [], Termin.hop nexCond.th⟩
    let lazy ← lazyShut o lazy
    copyL ⟨nexCond.laz, jmp0 o⟩ lazy

/-- **The case `%6` of `run` for a goal `%next laz th`**, with the runs of
the test and the branches as parameters.  `fuel` bounds the times the case
runs itself again with another goal (after `+leap`, after `+kerf`): it does
so at most twice in a row, so `3` is enough (`none` past it, a departure
from the Hoon only where it would loop).

A finding, from runs of `finishLF` and `execEntry` on concrete inputs: when
a `%6` (the outer one) is compiled for a goal whose lazy need has forks, and
one of its branches is again such a `%6` (the inner one), `+sect` of the
inner `%6` reads a proxy made in one inner branch through a new parameter of
the inner join, to which the other inner branch passes `~` (the parameter
is poisoned); `+sect` of the outer `%6` then threads that parameter through
the outer join, which moves it on, poison included, on the path through the
other inner branch.  Smallest case: `[7 [6 [0 2] [0 2] [6 [0 2] [3 [0 14]]
[0 1]]] [6 [1 1] [0 0] [0 3]]]` on `[1 5 7 8]`, which `+mink` takes to
`[5 7 8]`.

This is no bug of anything.  The interpreter used to delete a parameter
passed `~`, and then that move crashed it: on the real compiler
(2026-11-23), of 162 formulas on which this model's code got stuck in the
old model of the interpreter, 85 crashed the interpreter in the code of `+comp` before `+optimize` (the
others have a constant test or a constant part such as `[3 [1 1]]`, which
`+know` folds and this model does not), and none after it.  The interpreter
now keeps such a register poisoned (`+move` copies the poison, only `+read`
fails on it), and all 162 run right before and after `+optimize`.
-/
def sixNextL [HoonMapKeys Map] (rp rq rr : CGoalL S → List Nat → CM Map (NextL S)) (p q r : Nomm) :
    Nat → Lazy S → Jmp → List Nat → CM Map (NextL S)
  | 0, _, _, _ => fun _ => Option.none
  | fuel + 1, laz, th, region =>
    match leap laz q r with
    | Option.none => fun _ => Option.none
    | some (some (rest, bys)) => do
      let nex ← sixNextL rp rq rr p q r fuel rest th region
      copyAll nex bys
    | some Option.none =>
      if !(noneEquivalentL (mk Sure.bunt laz.fork laz.bond)) then
        if (whole q && whole r) || thisOnly laz || lazyBig (softLess noSoft laz) ||
            softFork noSoft (fun _ => false) laz then do
          let (out, pro) ← kerf ⟨laz, th⟩
          sixNextL rp rq rr p q r fuel (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region
        else sixNextFork rp rq rr p laz th region
      else sixNextSimple rp rq rr p laz th region

/-- **On a fork-free goal the case `%6` takes its simpler branch.** -/
theorem sixNextL_ofSure [HoonMapKeys Map] (rp rq rr : CGoalL S → List Nat → CM Map (NextL S)) (p q r : Nomm)
    (fuel : Nat) (s : Sure S) (th : Jmp) (region : List Nat) :
    sixNextL rp rq rr p q r (fuel + 1) (ofSure s) th region = sixNextSimple rp rq rr p (ofSure s) th region := by
  have hl : leap (ofSure s) q r = some Option.none := by simp [leap, ofSure]
  have hs : HoonSet.small (HoonSet.empty : S) = true :=
    (HoonSet.small_iff _).mpr (fun x hx => absurd hx (HoonSet.mem_empty x))
  have hn : noneEquivalentL (mk (Sure.bunt : Sure S) (ofSure s).fork (ofSure s).bond) = true := by
    simp [noneEquivalentL, ofSure, Sure.bunt, noneForks, noneBonds, hs]
  simp only [sixNextL, hl, hn, Bool.not_true, Bool.false_eq_true, if_false]

/-! ## `run` -/

/-- `run` of `+comp` over full lazy needs, with the parameter `region`: the
cases of `CompModel.lean` and `%6` for every goal.  `none` on the other
cases: they are not modelled. -/
def runL [HoonMapKeys Map] : Nomm → CGoalL S → List Nat → CM Map (NextL S)
  | Nomm.cons p q, goal, region => do
      let goal ← (match goal with
        | CGoalL.done => do
            let r ← re
            let o ← emit ⟨[], [], Termin.don r⟩
            pure (CGoalL.next (ofSure (lazyReg r)) (jmp0 o))
        | g => pure g : CM Map (CGoalL S))
      match goal with
      | CGoalL.pick _ _ => do
          let o ← emit ⟨[], [], Termin.bom Option.none⟩
          let nex2 ← runL q (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
          let nex2 ← pastL noCode nex2 p region
          let nex1 ← runL p (CGoalL.next (ofSure Sure.bunt) nex2.th) region
          copyL nex1 nex2.laz
      | CGoalL.next laz th => do
          let (hed, tel, o) ← splitL ⟨laz, th⟩
          let nexh ← pastL noCode ⟨hed, jmp0 o⟩ q region
          let nex2 ← runL q (CGoalL.next tel nexh.th) region
          let nex2 ← pastL noCode nex2 p region
          let nex1 ← runL p (CGoalL.next nexh.laz nex2.th) region
          copyL nex1 nex2.laz
      | CGoalL.done => fun _ => Option.none
  | Nomm.n0 ax, goal, _ =>
      if ax = 0 then bombL (match goal with | CGoalL.next _ th => some th.there | _ => Option.none)
      else do
        let nex ← simpleNextL goal
        if ax = 1 then pure nex else
        match fromL ax nex.laz with
        | some laz => pure ⟨laz, nex.th⟩
        | Option.none => fun _ => Option.none
  | Nomm.n1 k, goal, _ =>
      match goal with
      | CGoalL.done => do
          let r ← re
          let o ← emit ⟨[], [Pole.imm k r], Termin.don r⟩
          pure ⟨ofSure Sure.bunt, jmp0 o⟩
      | CGoalL.pick z o =>
          if k = A 0 then pure ⟨ofSure Sure.bunt, z⟩
          else if k = A 1 then pure ⟨ofSure Sure.bunt, o⟩
          else bombL Option.none
      | CGoalL.next laz th => do
          let o ← medeL th k laz
          pure ⟨ofSure Sure.bunt, jmp0 o⟩
  | Nomm.n3 p, goal, region =>
      match goal with
      | CGoalL.next laz th =>
          if noneEquivalentL laz then runL p (CGoalL.next laz th) region else do
            let a ← collapseLazyAtomL ⟨laz, th⟩
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← forl r o
                let r' ← re
                let oc ← emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩
                runL p (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
      | CGoalL.pick z o => do
          let r ← re
          let oc ← emit ⟨[], [], Termin.clq r z o⟩
          runL p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
      | CGoalL.done => do
          let (o0, o1) ← doneBlocks
          let r ← re
          let oc ← emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩
          runL p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
  | Nomm.n4 p, goal, region =>
      match goal with
      | CGoalL.done => do
          let pro ← re
          let arg ← re
          let o ← emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩
          runL p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
      | CGoalL.pick z o => do
          let pro ← re
          let arg ← re
          let o' ← emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩
          runL p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
      | CGoalL.next laz th => do
          let a ← collapseLazyAtomL ⟨laz, th⟩
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← re
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CM Map (Nat × Nat))
          let arg ← re
          let o ← emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩
          runL p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
  | Nomm.n5 p q, goal, region => do
      let rp ← re
      let rq ← re
      let o ← (match goal with
        | CGoalL.pick z o => emit ⟨[], [], Termin.eqq rp rq z o⟩
        | CGoalL.done => do
            let (o0, o1) ← doneBlocks
            emit ⟨[], [], Termin.eqq rp rq (jmp0 o0) (jmp0 o1)⟩
        | CGoalL.next laz th => do
            let a ← collapseLazyAtomL ⟨laz, th⟩
            match a with
            | Option.none =>
                if th.args = [] then emit ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩
                else fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← forl r o
                emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩ : CM Map Nat)
      let nexq ← runL q (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← pastL noCode nexq p region
      let nexp ← runL p (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      copyL nexp nexq.laz
  | Nomm.n6 p q r, goal, region =>
      match goal with
      | CGoalL.next laz th => sixNextL (runL p) (runL q) (runL r) p q r 3 laz th region
      | _ => do
          let nex1 ← runL r goal region
          let nex0 ← runL q goal region
          let yes ← emit ⟨[], [], Termin.hop nex0.th⟩
          let nuh ← emit ⟨[], [], Termin.hop nex1.th⟩
          setTag yes region
          setTag nuh region
          if nex0.th.args ≠ [] then fun _ => Option.none else
          if nex1.th.args ≠ [] then fun _ => Option.none else
          let lazy ← liftO (pastFork noCode (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p)
          let nexCond ← runL p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
          if !(lazyBig (softLess noSoft lazy)) then copyL nexCond lazy else do
            let o ← emit ⟨[], [], Termin.hop nexCond.th⟩
            let lazy ← lazyShut o lazy
            copyL ⟨nexCond.laz, jmp0 o⟩ lazy
  | Nomm.n7 p q, goal, region => do
      let nex ← runL q goal region
      runL p nex.goal region
  | Nomm.n10 a v q, goal, region => do
      let next ← simpleNextL goal
      let (don, rec, o) ← intoL next a
      let nexR ← pastL noCode ⟨rec, jmp0 o⟩ v region
      let nexDon ← runL v (CGoalL.next don nexR.th) region
      let nexDon ← pastL noCode nexDon q region
      let nexRec ← runL q (CGoalL.next nexR.laz nexDon.th) region
      copyL nexRec nexDon.laz
  | _, _, _ => fun _ => Option.none

/-- **The case `%6` of `runL` for a goal `%next`** is `sixNextL` with the
runs of the test and the branches. -/
theorem runL_n6_next (p q r : Nomm) (laz : Lazy S) (th : Jmp) (region : List Nat) [HoonMapKeys Map] :
    (runL (Nomm.n6 p q r) (CGoalL.next laz th) region : CM Map (NextL S)) =
      sixNextL (runL p) (runL q) (runL r) p q r 3 laz th region := by
  unfold runL; rfl

end Comp
end SkaModel
end Formalization
