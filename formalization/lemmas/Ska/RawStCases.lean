import lemmas.Ska.RawStCall
import lemmas.Ska.SccLoopSoft2
import lemmas.Ska.CompRunLCH

/-!
# The cases of the run over a lift (track O13)

The run induction (`RunOK` of `runLCS2` over `CMS`, of `runLCH` over `CM`) case by case, ONE lemma
per case for both monads: the text of a case is written once over a state monad `StateT σ Option`
whose state projects to a `Gen` by `π`, with its `CM` steps under a lift `lf` (`LiftOK π lf`:
`liftS` over `CMS`, the identity over `CM`) and its monad-own steps (`+collapse-lazy-atom`,
`+mede`, `+kerf`, the tail of `%6` for `%pick`) as parameters with their spec in the outer frame.
`runLCS2` and `runLCH` are these texts at their own lift (`runLCS2_eq_consG`, ...: `rfl`).

* `LiftOK`, `liftOK_liftS`, `liftOK_id`.
* The generic case texts `consG`, `n3G`, `n4G`, `n5G`, `n6G`, `n10G`, `n11sG`, `n11dG`, `n12G`.

Since track O18 the texts are at a general soft map `sf` (the lift keeps it, `LiftOK`; each case chains
its sub-runs' maps), the `+soft-ask` steps go through `OSt.ask`, and `post_meanS` makes its entry through
`o_softBond`; so **`runOK_runLCS2`** is at the real map `(·.soft)` (`runOK_runLCH` at `fun _ => softNil`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S] {sm0 sm : Map SoftCall}

/-- **A lift of `CM`** into `StateT σ Option` over the projection `π`: a lifted step runs the
`CM` step on the projection. -/
def LiftOK {σ : Type} (π : σ → Comp.Gen Map) (sf : σ → Map SoftCall) (lf : ∀ {α : Type}, CM Map α → StateT σ Option α) :
    Prop :=
  ∀ {α : Type} (m : CM Map α) (s s' : σ) (x : α), lf m s = some (x, s') → m (π s) = some (x, π s') ∧ sf s' = sf s

theorem LiftOK.r {σ : Type} {π : σ → Comp.Gen Map} {sf : σ → Map SoftCall} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    (hl : LiftOK π sf lf) {α : Type} {m : CM Map α} {s s' : σ} {x : α} (e : lf m s = some (x, s')) :
    m (π s) = some (x, π s') := (hl m s s' x e).1

theorem LiftOK.m {σ : Type} {π : σ → Comp.Gen Map} {sf : σ → Map SoftCall} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    (hl : LiftOK π sf lf) {α : Type} {m : CM Map α} {s s' : σ} {x : α} (e : lf m s = some (x, s')) :
    sf s' = sf s := (hl m s s' x e).2

theorem liftOK_liftS : LiftOK (Map := Map) (fun s : GenSf Map => s.g) (fun s => s.soft) (fun m => liftS m) :=
  fun _ _ _ _ e => liftS_run e

theorem liftOK_id : LiftOK (Map := Map) id (fun _ => softNil) (fun m => m) := fun _ _ _ _ e => ⟨e, rfl⟩

/-! ## The case texts over a lift -/

section Texts
variable {σ : Type} (lf : ∀ {α : Type}, CM Map α → StateT σ Option α)

/-- The case `%cons` of `+run`. -/
def consG (cod : Bell → Option Bool) (rp rq : CGoalL S → List Nat → StateT σ Option (NextL S)) (p q : Nomm)
    (goal : CGoalL S) (region : List Nat) : StateT σ Option (NextL S) := do
  let goal ← (match goal with
    | CGoalL.done => do
        let r ← lf re
        let o ← lf (emit ⟨[], [], Termin.don r⟩)
        pure (CGoalL.next (ofSure (lazyReg r)) (jmp0 o))
    | g => pure g : StateT σ Option (CGoalL S))
  match goal with
  | CGoalL.pick _ _ => do
      let o ← lf (emit ⟨[], [], Termin.bom Option.none⟩)
      let nex2 ← rq (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
      let nex2 ← lf (pastL cod nex2 p region)
      let nex1 ← rp (CGoalL.next (ofSure Sure.bunt) nex2.th) region
      lf (copyL nex1 nex2.laz)
  | CGoalL.next laz th => do
      let (hed, tel, o) ← lf (splitL ⟨laz, th⟩)
      let nexh ← lf (pastL cod ⟨hed, jmp0 o⟩ q region)
      let nex2 ← rq (CGoalL.next tel nexh.th) region
      let nex2 ← lf (pastL cod nex2 p region)
      let nex1 ← rp (CGoalL.next nexh.laz nex2.th) region
      lf (copyL nex1 nex2.laz)
  | CGoalL.done => fun _ => Option.none

/-- The case `%3`. -/
def n3G (col : NextL S → StateT σ Option (Option (Nat × Nat))) (rp : CGoalL S → List Nat → StateT σ Option (NextL S))
    (goal : CGoalL S) (region : List Nat) : StateT σ Option (NextL S) :=
  match goal with
  | CGoalL.next laz th =>
      if noneEquivalentL laz then rp (CGoalL.next laz th) region else do
        let a ← col ⟨laz, th⟩
        match a with
        | Option.none => fun _ => Option.none
        | some (r, o) => do
            let (z, o') ← lf (forl r o)
            let r' ← lf re
            let oc ← lf (emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩)
            rp (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
  | CGoalL.pick z o => do
      let r ← lf re
      let oc ← lf (emit ⟨[], [], Termin.clq r z o⟩)
      rp (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
  | CGoalL.done => do
      let (o0, o1) ← lf doneBlocks
      let r ← lf re
      let oc ← lf (emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩)
      rp (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region

/-- The case `%4`. -/
def n4G (col : NextL S → StateT σ Option (Option (Nat × Nat))) (rp : CGoalL S → List Nat → StateT σ Option (NextL S))
    (goal : CGoalL S) (region : List Nat) : StateT σ Option (NextL S) :=
  match goal with
  | CGoalL.done => do
      let pro ← lf re
      let arg ← lf re
      let o ← lf (emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩)
      rp (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
  | CGoalL.pick z o => do
      let pro ← lf re
      let arg ← lf re
      let o' ← lf (emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩)
      rp (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
  | CGoalL.next laz th => do
      let a ← col ⟨laz, th⟩
      let (pro, th') ← (match a with
        | some x => pure x
        | Option.none => do
            let r ← lf re
            if th.args = [] then pure (r, th.there) else fun _ => Option.none : StateT σ Option (Nat × Nat))
      let arg ← lf re
      let o ← lf (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩)
      rp (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region

/-- The case `%5`. -/
def n5G (cod : Bell → Option Bool) (col : NextL S → StateT σ Option (Option (Nat × Nat)))
    (rp rq : CGoalL S → List Nat → StateT σ Option (NextL S)) (p : Nomm)
    (goal : CGoalL S) (region : List Nat) : StateT σ Option (NextL S) := do
  let rp' ← lf re
  let rq' ← lf re
  let o ← (match goal with
    | CGoalL.pick z o => lf (emit ⟨[], [], Termin.eqq rp' rq' z o⟩)
    | CGoalL.done => do
        let (o0, o1) ← lf doneBlocks
        lf (emit ⟨[], [], Termin.eqq rp' rq' (jmp0 o0) (jmp0 o1)⟩)
    | CGoalL.next laz th => do
        let a ← col ⟨laz, th⟩
        match a with
        | Option.none =>
            if th.args = [] then lf (emit ⟨[], [Pole.equ rp' rq'], Termin.hop (jmp0 th.there)⟩)
            else fun _ => Option.none
        | some (r, o) => do
            let (z, o') ← lf (forl r o)
            lf (emit ⟨[], [], Termin.eqq rp' rq' (jmp0 z) (jmp0 o')⟩) : StateT σ Option Nat)
  let nexq ← rq (CGoalL.next (ofSure (lazyReg rq')) (jmp0 o)) region
  let nexq ← lf (pastL cod nexq p region)
  let nexp ← rp (CGoalL.next (ofSure (lazyReg rp')) nexq.th) region
  lf (copyL nexp nexq.laz)

/-- The case `%6` for a goal that is not `%next` (`fin`: the monad's tail after the test's run). -/
def n6G (cod : Bell → Option Bool) (fin : NextL S → Lazy S → StateT σ Option (NextL S))
    (rp rq rr : CGoalL S → List Nat → StateT σ Option (NextL S)) (p : Nomm)
    (goal : CGoalL S) (region : List Nat) : StateT σ Option (NextL S) := do
  let nex1 ← rr goal region
  let nex0 ← rq goal region
  let yes ← lf (emit ⟨[], [], Termin.hop nex0.th⟩)
  let nuh ← lf (emit ⟨[], [], Termin.hop nex1.th⟩)
  lf (setTag yes region)
  lf (setTag nuh region)
  if nex0.th.args ≠ [] then fun _ => Option.none else
  if nex1.th.args ≠ [] then fun _ => Option.none else
  let lazy ← lf (liftO (pastFork cod (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p))
  let nexCond ← rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
  fin nexCond lazy

/-- The case `%10`. -/
def n10G (cod : Bell → Option Bool) (rv rq : CGoalL S → List Nat → StateT σ Option (NextL S)) (a : Nat) (v q : Nomm)
    (goal : CGoalL S) (region : List Nat) : StateT σ Option (NextL S) := do
  let next ← lf (simpleNextL goal)
  let (don, rec, o) ← lf (intoL next a)
  let nexR ← lf (pastL cod ⟨rec, jmp0 o⟩ v region)
  let nexDon ← rv (CGoalL.next don nexR.th) region
  let nexDon ← lf (pastL cod nexDon q region)
  let nexRec ← rq (CGoalL.next nexR.laz nexDon.th) region
  lf (copyL nexRec nexDon.laz)

/-- The case `%11` static. -/
def n11sG (snd : Nomm → NeedOrd → Bool) (rq : CGoalL S → List Nat → StateT σ Option (NextL S)) (tag : Nat) (q : Nomm)
    (body : Noun) (goal : CGoalL S) (region : List Nat) : StateT σ Option (NextL S) :=
  if !(hintStatic tag) then rq goal region else do
  let nex ← lf (simpleNextL goal)
  let nex ← lf (pastIfL snd nex q region)
  let epil ← lf (emit ⟨[], [Pole.hse tag body], Termin.hop nex.th⟩)
  let nexFol ← rq (CGoalL.next nex.laz (jmp0 epil)) region
  let nexFol ← lf (lazyBound nexFol region)
  let prol ← lf (emit ⟨[], [Pole.hsp tag body], Termin.hop nexFol.th⟩)
  pure ⟨nexFol.laz, jmp0 prol⟩

/-- The case `%11` dynamic. -/
def n11dG (cod : Bell → Option Bool) (snd : Nomm → NeedOrd → Bool) (rh rq : CGoalL S → List Nat → StateT σ Option (NextL S))
    (tag : Nat) (h q : Nomm) (body : Noun) (goal : CGoalL S) (region : List Nat) : StateT σ Option (NextL S) :=
  if !(hintDynamic tag) then do
    let nexFol ← rq goal region
    if safeNomm h then pure nexFol else do
    let nexFol ← lf (pastL cod nexFol h region)
    let nexToke ← rh (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
    lf (copyL nexToke nexFol.laz)
  else do
  let nex ← lf (simpleNextL goal)
  let nex ← lf (pastIfL snd nex q region)
  let toke ← lf (re)
  let epil ← lf (emit ⟨[], [Pole.hde tag toke body], Termin.hop nex.th⟩)
  let nexFol1 ← rq (CGoalL.next nex.laz (jmp0 epil)) region
  let nexFol2 ← lf (lazyBound nexFol1 region)
  let prol ← lf (emit ⟨[], [Pole.hdp tag toke body], Termin.hop nexFol2.th⟩)
  let nexToke ← rh (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
  lf (copyL nexToke nexFol2.laz)

/-- The case `%12` (`kf`: the monad's `+kerf`). -/
def n12G (cod : Bell → Option Bool) (kf : NextL S → StateT σ Option (Nat × Nat))
    (rp rq : CGoalL S → List Nat → StateT σ Option (NextL S)) (p : Nomm)
    (goal : CGoalL S) (region : List Nat) : StateT σ Option (NextL S) := do
  let nex ← lf (simpleNextL goal)
  let (out, pro) ← kf nex
  let rPath ← lf (re)
  let rRef ← lf (re)
  let oSpy ← lf (emit ⟨[], [Pole.spy rRef rPath pro], Termin.hop (jmp0 out)⟩)
  let nexPath ← rq (CGoalL.next (ofSure (lazyReg rPath)) (jmp0 oSpy)) region
  let nexPath ← lf (pastL cod nexPath p region)
  let nexRef ← rp (CGoalL.next (ofSure (lazyReg rRef)) nexPath.th) region
  lf (copyL nexRef nexPath.laz)

end Texts

/-! ## `runLCS2` and `runLCH` are the texts at their lift -/

section Eqs
variable (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (region : List Nat)

/-- The `%6` tail of `runLCS2` for `%pick`. -/
def finS (nexCond : NextL S) (lazy : Lazy S) : CMS Map (NextL S) :=
  withSoft fun sf => if !(lazyBig (softLess sf lazy)) then liftS (copyL nexCond lazy) else do
    let o ← liftS (emit ⟨[], [], Termin.hop nexCond.th⟩)
    let lazy ← lazyShutS o lazy
    liftS (copyL ⟨nexCond.laz, jmp0 o⟩ lazy)

/-- The `%6` tail of `runLCH` for `%pick`. -/
def finM (nexCond : NextL S) (lazy : Lazy S) : CM Map (NextL S) :=
  if !(lazyBig (softLess noSoft lazy)) then copyL nexCond lazy else do
    let o ← emit ⟨[], [], Termin.hop nexCond.th⟩
    let lazy ← lazyShut o lazy
    copyL ⟨nexCond.laz, jmp0 o⟩ lazy

/-- The need of a `%mean`'s trap arm: none with a constant (`+mean-konst`), else `env.need`. -/
def meanBNed (b : Bell) (k : Option Noun) : Option NeedOrd :=
  match meanKonst env b k with | some _ => some NeedOrd.none | Option.none => env.need b

/-- The case `%mean` of `runLCS2` (the soft run's own text). -/
def meanS (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (p : Nomm) (b : Bell) (q : Nomm) (body : Noun)
    (k : Option Noun) (goal : CGoalL S) : CMS Map (NextL S) :=
  let konst := meanKonst env b k
  match meanBNed env b k with
  | Option.none => fun _ => Option.none
  | some bNed => do
      let subNed ← liftS (needOrdAllocRegs bNed)
      let subV := flattenNeed subNed
      let nex ← liftS (simpleNextL goal)
      let nex ← liftS (pastIfL snd nex q region)
      let epil ← liftS (emit ⟨[], [match konst with
        | some n => Pole.hce n body | Option.none => Pole.hme b subV body], Termin.hop nex.th⟩)
      let nexFol1 ← rq (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol2 ← liftS (lazyBound nexFol1 region)
      let prol ← liftS (emit ⟨[], [match konst with
        | some n => Pole.hcp n body | Option.none => Pole.hmp b subV body], Termin.hop nexFol2.th⟩)
      let nexArg0 : NextL S := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩
      let nexArg ← (if snd p bNed then pure nexArg0 else do
        softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol2.th.there (some (epil, body))
        softBond nexArg0 region : CMS Map (NextL S))
      let nexTrap ← rp (CGoalL.next nexArg.laz nexArg.th) region
      liftS (copyL nexTrap nexFol2.laz)

theorem runLCS2_eq_meanS (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun) (goal : CGoalL S) :
    runLCS2 (Map := Map) env snd sup (Nomm.mean p b q body k) goal region =
      meanS env snd region (runLCS2 env snd sup p) (runLCS2 env snd sup q) p b q body k goal := rfl

theorem runLCS2_eq_consG (p q : Nomm) (goal : CGoalL S) :
    runLCS2 (Map := Map) env snd sup (Nomm.cons p q) goal region =
      consG (fun m => liftS m) env.cod (runLCS2 env snd sup p) (runLCS2 env snd sup q) p q goal region := rfl

theorem runLCS2_eq_n3G (p : Nomm) (goal : CGoalL S) :
    runLCS2 (Map := Map) env snd sup (Nomm.n3 p) goal region =
      n3G (fun m => liftS m) collapseLazyAtomLS (runLCS2 env snd sup p) goal region := by
  cases goal <;> rfl

theorem runLCS2_eq_n4G (p : Nomm) (goal : CGoalL S) :
    runLCS2 (Map := Map) env snd sup (Nomm.n4 p) goal region =
      n4G (fun m => liftS m) collapseLazyAtomLS (runLCS2 env snd sup p) goal region := by
  cases goal <;> rfl

theorem runLCS2_eq_n5G (p q : Nomm) (goal : CGoalL S) :
    runLCS2 (Map := Map) env snd sup (Nomm.n5 p q) goal region =
      n5G (fun m => liftS m) env.cod collapseLazyAtomLS (runLCS2 env snd sup p) (runLCS2 env snd sup q) p goal region := rfl

theorem runLCS2_eq_n6G (p q r : Nomm) (goal : CGoalL S) (hg : ∀ laz th, goal ≠ CGoalL.next laz th) :
    runLCS2 (Map := Map) env snd sup (Nomm.n6 p q r) goal region =
      n6G (fun m => liftS m) env.cod finS (runLCS2 env snd sup p) (runLCS2 env snd sup q) (runLCS2 env snd sup r) p
        goal region := by
  cases goal with
  | next laz th => exact absurd rfl (hg laz th)
  | pick z o => rfl
  | done => rfl

theorem runLCS2_eq_n10G (a : Nat) (v q : Nomm) (goal : CGoalL S) :
    runLCS2 (Map := Map) env snd sup (Nomm.n10 a v q) goal region =
      n10G (fun m => liftS m) env.cod (runLCS2 env snd sup v) (runLCS2 env snd sup q) a v q goal region := rfl

theorem runLCS2_eq_n11sG (tag : Nat) (q : Nomm) (body : Noun) (goal : CGoalL S) :
    runLCS2 (Map := Map) env snd sup (Nomm.n11s tag q body) goal region =
      n11sG (fun m => liftS m) snd (runLCS2 env snd sup q) tag q body goal region := rfl

theorem runLCS2_eq_n11dG (tag : Nat) (h q : Nomm) (body : Noun) (goal : CGoalL S) :
    runLCS2 (Map := Map) env snd sup (Nomm.n11d tag h q body) goal region =
      n11dG (fun m => liftS m) env.cod snd (runLCS2 env snd sup h) (runLCS2 env snd sup q) tag h q body goal region := rfl

theorem runLCS2_eq_n12G (p q : Nomm) (goal : CGoalL S) :
    runLCS2 (Map := Map) env snd sup (Nomm.n12 p q) goal region =
      n12G (fun m => liftS m) env.cod kerfS (runLCS2 env snd sup p) (runLCS2 env snd sup q) p goal region := rfl

variable (mono : Bool)

theorem runLCH_eq_consG (p q : Nomm) (goal : CGoalL S) :
    runLCH (Map := Map) env snd mono sup (Nomm.cons p q) goal region =
      consG (fun m => m) env.cod (runLCH env snd mono sup p) (runLCH env snd mono sup q) p q goal region := rfl

theorem runLCH_eq_n3G (p : Nomm) (goal : CGoalL S) :
    runLCH (Map := Map) env snd mono sup (Nomm.n3 p) goal region =
      n3G (fun m => m) collapseLazyAtomL (runLCH env snd mono sup p) goal region := by
  cases goal <;> rfl

theorem runLCH_eq_n6G (p q r : Nomm) (goal : CGoalL S) (hg : ∀ laz th, goal ≠ CGoalL.next laz th) :
    runLCH (Map := Map) env snd mono sup (Nomm.n6 p q r) goal region =
      n6G (fun m => m) env.cod finM (runLCH env snd mono sup p) (runLCH env snd mono sup q) (runLCH env snd mono sup r) p
        goal region := by
  cases goal with
  | next laz th => exact absurd rfl (hg laz th)
  | pick z o => rfl
  | done => rfl

theorem runLCH_eq_n4G (p : Nomm) (goal : CGoalL S) :
    runLCH (Map := Map) env snd mono sup (Nomm.n4 p) goal region =
      n4G (fun m => m) collapseLazyAtomL (runLCH env snd mono sup p) goal region := by
  cases goal <;> rfl

theorem runLCH_eq_n5G (p q : Nomm) (goal : CGoalL S) :
    runLCH (Map := Map) env snd mono sup (Nomm.n5 p q) goal region =
      n5G (fun m => m) env.cod collapseLazyAtomL (runLCH env snd mono sup p) (runLCH env snd mono sup q) p goal
        region := rfl

theorem runLCH_eq_n10G (a : Nat) (v q : Nomm) (goal : CGoalL S) :
    runLCH (Map := Map) env snd mono sup (Nomm.n10 a v q) goal region =
      n10G (fun m => m) env.cod (runLCH env snd mono sup v) (runLCH env snd mono sup q) a v q goal region := rfl

theorem runLCH_eq_n11sG (tag : Nat) (q : Nomm) (body : Noun) (goal : CGoalL S) :
    runLCH (Map := Map) env snd mono sup (Nomm.n11s tag q body) goal region =
      n11sG (fun m => m) snd (runLCH env snd mono sup q) tag q body goal region := rfl

theorem runLCH_eq_n11dG (tag : Nat) (h q : Nomm) (body : Noun) (goal : CGoalL S) :
    runLCH (Map := Map) env snd mono sup (Nomm.n11d tag h q body) goal region =
      n11dG (fun m => m) env.cod snd (runLCH env snd mono sup h) (runLCH env snd mono sup q) tag h q body goal
        region := rfl

theorem runLCH_eq_n12G (p q : Nomm) (goal : CGoalL S) :
    runLCH (Map := Map) env snd mono sup (Nomm.n12 p q) goal region =
      n12G (fun m => m) env.cod kerf (runLCH env snd mono sup p) (runLCH env snd mono sup q) p goal region := rfl

end Eqs

/-! ## Small facts of the steps -/

theorem splitL_o {nex : NextL S} {g g' : Comp.Gen Map} {x : Lazy S × Lazy S × Nat}
    (e : (splitL nex : CM Map (Lazy S × Lazy S × Nat)) g = some (x, g')) : x.2.2 = g.bo := by
  unfold splitL at e
  obtain ⟨o, g1, e1, e⟩ := bind_some e
  obtain ⟨⟨d, r⟩, g2, e2, e⟩ := bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact (emit_lab e1).1

theorem intoL_o {nex : NextL S} {axe : Nat} {g g' : Comp.Gen Map} {x : Lazy S × Lazy S × Nat}
    (e : (intoL nex axe : CM Map (Lazy S × Lazy S × Nat)) g = some (x, g')) : x.2.2 = g.bo := by
  unfold intoL at e
  obtain ⟨o, g1, e1, e⟩ := bind_some e
  obtain ⟨⟨d, r⟩, g2, e2, e⟩ := bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact (emit_lab e1).1

/-- `+forl`'s two blocks are new. -/
theorem forl_lab {r o : Nat} {g g' : Comp.Gen Map} {x : Nat × Nat} (e : (forl r o : CM Map (Nat × Nat)) g = some (x, g')) :
    g.bo ≤ x.1 ∧ g.bo ≤ x.2 := by
  unfold forl at e
  obtain ⟨r0, g1, e1, e⟩ := bind_some e
  obtain ⟨r1, g2, e2, e⟩ := bind_some e
  obtain ⟨barg, g3, e3, e⟩ := bind_some e
  obtain ⟨i0, g4, e4, e⟩ := bind_some e
  obtain ⟨i1, g5, e5, e⟩ := bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  have b1 := (QM.re'.q _ _ _ e1).2
  have b2 := (QM.re'.q _ _ _ e2).2
  obtain ⟨h3, rfl⟩ := emit_lab e3
  obtain ⟨h4, rfl⟩ := emit_lab e4
  obtain ⟨h5, rfl⟩ := emit_lab e5
  simp only [emitted_bo] at h4 h5
  show g.bo ≤ i0 ∧ g.bo ≤ i1
  omega

/-- `+done-blocks`' two blocks are new. -/
theorem doneBlocks_lab {g g' : Comp.Gen Map} {x : Nat × Nat} (e : (doneBlocks : CM Map (Nat × Nat)) g = some (x, g')) :
    g.bo ≤ x.1 ∧ g.bo ≤ x.2 := by
  unfold doneBlocks at e
  obtain ⟨r0, g1, e1, e⟩ := bind_some e
  obtain ⟨r1, g2, e2, e⟩ := bind_some e
  obtain ⟨i0, g3, e3, e⟩ := bind_some e
  obtain ⟨i1, g4, e4, e⟩ := bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  have b1 := (QM.re'.q _ _ _ e1).2
  have b2 := (QM.re'.q _ _ _ e2).2
  obtain ⟨h3, rfl⟩ := emit_lab e3
  obtain ⟨h4, rfl⟩ := emit_lab e4
  simp only [emitted_bo] at h4
  show g.bo ≤ i0 ∧ g.bo ≤ i1
  omega

/-- **`+past-if`** hands on its input's jump or a new hop. -/
theorem pastIfL_th {snd : Nomm → NeedOrd → Bool} {nex nex' : NextL S} {nom : Nomm} {region : List Nat}
    {g g' : Comp.Gen Map} (e : (pastIfL snd nex nom region : CM Map (NextL S)) g = some (nex', g')) :
    nex'.th = nex.th ∨ nex'.th = jmp0 g.bo := by
  unfold pastIfL at e
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact Or.inl rfl
  · obtain ⟨o, g1, e1, e⟩ := bind_some e
    have ho := (emit_lab e1).1
    obtain ⟨_, g2, e2, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact Or.inr (by rw [ho])

/-- **`+past-if`**: the result's entries are the input's and the new hop. -/
theorem pastIfL_lab {Q : Nat → Prop} {snd : Nomm → NeedOrd → Bool} {nex nex' : NextL S} {nom : Nomm}
    {region : List Nat} {g g' : Comp.Gen Map} (e : (pastIfL snd nex nom region : CM Map (NextL S)) g = some (nex', g'))
    (hq : ∀ e ∈ entries nex.laz, Q e.1) (ho : g.bo < g'.bo → Q g.bo) : ∀ e ∈ entries nex'.laz, Q e.1 := by
  unfold pastIfL at e
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact hq
  · obtain ⟨o, g1, e1, e⟩ := bind_some e
    rw [emit_apply] at e1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
    obtain ⟨_, g2, e2, e⟩ := bind_some e
    have hb2 := ((QM.setTag' _ _).q _ _ _ e2).2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    have ho' := ho (by rw [hb2]; exact Nat.lt_succ_self _)
    rcases nex with ⟨⟨s, f, b⟩, th⟩
    intro x hx
    simp only [sure_mk, fork_mk, bond_mk, entries, bondEntries, forkEntries, List.mem_append, List.mem_cons,
      List.nil_append, List.append_nil, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | hx) | hx
    · exact ho'
    · exact hq x (by simp only [entries, List.mem_append]; exact Or.inl hx)
    · exact hq x (by simp only [entries, List.mem_append]; exact Or.inr hx)

theorem lazyBound_th {nex nex' : NextL S} {region : List Nat} {g g' : Comp.Gen Map}
    (e : (lazyBound nex region : CM Map (NextL S)) g = some (nex', g')) : nex'.th = jmp0 g.bo := by
  unfold lazyBound at e
  obtain ⟨o, g1, e1, e⟩ := bind_some e
  have ho := (emit_lab e1).1
  obtain ⟨_, g2, e2, e⟩ := bind_some e
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); rw [ho]
  · cases e

/-! ## Steps in the outer frame -/

theorem oJ_two {goal : CGoalL S} {g0 g : Comp.Gen Map} {z o : Jmp} (Jz : OJ goal g0 g z) (Jo : OJ goal g0 g o) :
    ∀ j ∈ [z, o], OJ goal g0 g j := by
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · exact Jz
  · exact Jo

/-- The lazy condition of `OLz`, as `labs_iff` states it. -/
theorem oLz_of {goal : CGoalL S} {g0 g : Comp.Gen Map} {l : Lazy S}
    (h : ∀ e ∈ entries l, 1 ≤ e.1 ∧ e.1 < g.bo ∧ (g0.bo ≤ e.1 ∨ GEnt goal e.1) ∧ ¬ PL sm e.1) : OLz goal g0 g l sm :=
  labs_iff.mpr h

/-- A jump handed on with no argument is the plain jump to its target. -/
theorem oJ_jmp0 {goal : CGoalL S} {g0 g : Comp.Gen Map} {th : Jmp} (J : OJ goal g0 g th) : OJ goal g0 g (jmp0 th.there) := by
  obtain ⟨j, a, t⟩ := J
  cases th
  simp only at a
  subst a
  exact ⟨j, rfl, t⟩

/-- **`+past`** in the outer frame. -/
theorem o_pastL {goal : CGoalL S} {cod : Bell → Option Bool} {nex nex' : NextL S} {p : Nomm} {region : List Nat}
    {g g1 g2 : Comp.Gen Map} (O : OSt goal g g1 sm0 sm) (J : OJ goal g g1 nex.th) (L : OLz goal g g1 nex.laz sm)
    (e : (pastL cod nex p region : CM Map (NextL S)) g1 = some (nex', g2)) :
    OSt goal g g2 sm0 sm ∧ Fr (OT g goal) g1 g2 ∧ OJ goal g g2 nex'.th ∧ OLz goal g g2 nex'.laz sm := by
  obtain ⟨O2, F2, J2⟩ := O.trip (π := id) (hr_pastL (T := OT g goal) (A := GEnt goal) cod nex p region) ⟨J.1, J.2.2⟩ e
  refine ⟨O2, F2, ?_, OLz.hop L O.rg.rk.1 O.fr.bo F2.bo (fun _ hx => O.plb hx) (fun hq ho => pastL_lab e hq ho)⟩
  rcases pastL_th e with e' | e'
  · rw [e']; exact J.fr F2
  · rw [e'] at J2 ⊢; exact oJ_new J2 O.fr.bo

/-- **`+past-if`** in the outer frame. -/
theorem o_pastIfL {goal : CGoalL S} {snd : Nomm → NeedOrd → Bool} {nex nex' : NextL S} {p : Nomm} {region : List Nat}
    {g g1 g2 : Comp.Gen Map} (O : OSt goal g g1 sm0 sm) (J : OJ goal g g1 nex.th) (L : OLz goal g g1 nex.laz sm)
    (e : (pastIfL snd nex p region : CM Map (NextL S)) g1 = some (nex', g2)) :
    OSt goal g g2 sm0 sm ∧ Fr (OT g goal) g1 g2 ∧ OJ goal g g2 nex'.th ∧ OLz goal g g2 nex'.laz sm := by
  obtain ⟨O2, F2, J2⟩ := O.trip (π := id) (hr_pastIfL (T := OT g goal) (A := GEnt goal) snd nex p region) ⟨J.1, J.2.2⟩ e
  refine ⟨O2, F2, ?_, OLz.hop L O.rg.rk.1 O.fr.bo F2.bo (fun _ hx => O.plb hx) (fun hq ho => pastIfL_lab e hq ho)⟩
  rcases pastIfL_th e with e' | e'
  · rw [e']; exact J.fr F2
  · rw [e'] at J2 ⊢; exact oJ_new J2 O.fr.bo

/-- **`+lazy-bound`** in the outer frame. -/
theorem o_lazyBound {goal : CGoalL S} {nex nex' : NextL S} {region : List Nat} {g g1 g2 : Comp.Gen Map}
    (O : OSt goal g g1 sm0 sm) (J : OJ goal g g1 nex.th) (L : OLz goal g g1 nex.laz sm)
    (e : (lazyBound nex region : CM Map (NextL S)) g1 = some (nex', g2)) :
    OSt goal g g2 sm0 sm ∧ Fr (OT g goal) g1 g2 ∧ OJ goal g g2 nex'.th ∧ OLz goal g g2 nex'.laz sm := by
  obtain ⟨O2, F2, J2⟩ := O.trip (π := id) (hr_lazyBound (T := OT g goal) (A := GEnt goal) nex region) ⟨J.1, J.2.2⟩ e
  refine ⟨O2, F2, ?_, OLz.hop L O.rg.rk.1 O.fr.bo F2.bo (fun _ hx => O.plb hx) (fun hq ho => lazyBound_lab e hq ho)⟩
  rw [lazyBound_th e] at J2 ⊢; exact oJ_new J2 O.fr.bo

/-- **The head of a hint**: `+simple-next`, `+past-if`, a quiet step (`+re` of the token, or none),
the epilogue's hop (after a quiet start: the need's registers of `%mean`). -/
theorem o_hintHead {goal : CGoalL S} {snd : Nomm → NeedOrd → Bool} {q : Nomm} {region : List Nat}
    {g g0 g1 g2 g3 g4 : Comp.Gen Map} {nx nx' : NextL S} {B : List Pole} {epil : Nat} (h : RG g) (pre : RunPre goal g sm0)
    (O : OSt goal g g0 sm0 sm) (e1 : (simpleNextL goal : CM Map (NextL S)) g0 = some (nx, g1))
    (e2 : (pastIfL snd nx q region : CM Map (NextL S)) g1 = some (nx', g2)) (q3 : Quiet g2 g3)
    (e4 : (emit ⟨[], B, Termin.hop nx'.th⟩ : CM Map Nat) g3 = some (epil, g4)) :
    OSt goal g g4 sm0 sm ∧ OJ goal g g4 (jmp0 epil) ∧ OLz goal g g4 nx'.laz sm ∧ g.bo ≤ epil := by
  obtain ⟨O1, F1, J1, L1⟩ := o_simpleNextL h pre O e1
  obtain ⟨O2, F2, J2, L2⟩ := o_pastIfL O1 J1 L1 e2
  obtain ⟨O3, F3⟩ := O2.quiet q3
  obtain ⟨O4, F4, J4, h4⟩ := O3.emit rfl (fun j hj => by rw [finJumps_hop _ hj]; exact J2.fr F3) e4
  exact ⟨O4, oJ_new J4 h4, (L2.le F3.bo).le F4.bo, h4⟩

/-- **The middle of a hint**: the hinted formula's run into the epilogue, `+lazy-bound`, the
prologue's hop. -/
theorem o_hintMid {goal : CGoalL S} {region : List Nat} {g g4 g5 g6 g7 : Comp.Gen Map} {L : Lazy S} {epil prol : Nat}
    {nF nF2 : NextL S} {B : List Pole} {sm' : Map SoftCall} (h : RG g) (O : OSt goal g g4 sm0 sm)
    (J : OJ goal g g4 (jmp0 epil)) (Lz : OLz goal g g4 L sm)
    (H : RG g4 → RunPre (CGoalL.next L (jmp0 epil)) g4 sm → RunPost (CGoalL.next L (jmp0 epil)) g4 g5 nF sm sm')
    (e6 : (lazyBound nF region : CM Map (NextL S)) g5 = some (nF2, g6))
    (e7 : (emit ⟨[], B, Termin.hop nF2.th⟩ : CM Map Nat) g6 = some (prol, g7)) :
    OSt goal g g7 sm0 sm' ∧ OJ goal g g7 (jmp0 prol) ∧ OLz goal g g7 nF2.laz sm' ∧
      (∀ x, PL sm' x → PL sm x ∨ g4.bo ≤ x) ∧
      (∀ k e, HoonMap.get sm' k = some e → k < prol ∧ ∀ x, SoftLab e x → x < prol) ∧
      HoonMap.get g7.blocks prol = some ⟨[], B, Termin.hop nF2.th⟩ ∧ g4.bo ≤ prol ∧
      ∀ y ∈ Labs (entries nF2.laz), y < prol := by
  obtain ⟨P, F5, G5⟩ := O.sub h H ⟨J, Lz⟩
  obtain ⟨O6, F6, J6, L6⟩ := o_lazyBound P.st P.j P.lz e6
  obtain ⟨O7, F7, hb7, J7, h7, ho, -⟩ := O6.emitBlock (fun j hj' => by rw [finJumps_hop _ hj']; exact ⟨J6.1, J6.2.2⟩)
    (fun _ j hj' => by rw [finJumps_hop _ hj']; exact J6.2.1) e7
  exact ⟨O7, oJ_new (J7 rfl) h7, L6.le F7.bo, G5, by rw [ho]; exact O6.soft.lab, hb7,
    by rw [ho]; exact Nat.le_trans F5.bo F6.bo, fun y hy => by rw [ho]; exact (L6 y hy).2.1⟩

/-- **A block, then a run into it** with a sure lazy (`%3`, `%4`). -/
theorem o_emitRun {σ : Type} {π : σ → Comp.Gen Map} {sf : σ → Map SoftCall} {rp : CGoalL S → List Nat → StateT σ Option (NextL S)}
    (hp : RunOK π sf rp) {goal : CGoalL S} {sur : Sure S} {region : List Nat} {g : Comp.Gen Map} {s2 s3 s' : σ} {oc : Nat}
    {b : Blob} {nex : NextL S} (h : RG g) (O : OSt goal g (π s2) sm0 sm) (hb : b.par = [])
    (hj : ∀ j ∈ finJumps b.fin, OJ goal g (π s2) j) (e : (emit b : CM Map Nat) (π s2) = some (oc, π s3))
    (er : rp (CGoalL.next (ofSure sur) (jmp0 oc)) region s3 = some (nex, s')) (hs : sf s3 = sm) :
    OPost goal g (π s') nex sm0 (sf s') := by
  obtain ⟨O3, -, J3, h3⟩ := O.emit hb hj e
  exact (O3.sub h (hp.at er hs) ⟨oJ_new J3 h3, oLz_ofSure _⟩).1

/-! ## The monads' own steps, specified in the outer frame -/

section Specs
variable {σ : Type} (π : σ → Comp.Gen Map) (sf : σ → Map SoftCall)

/-- `+collapse-lazy-atom` of the monad (the soft map from the start's to the end's, `plain` / `last`
not growing: track O18). -/
def ColOK (col : NextL S → StateT σ Option (Option (Nat × Nat))) : Prop :=
  ∀ (goal : CGoalL S) (g0 : Comp.Gen Map) (sm0 : Map SoftCall) (nx : NextL S) (s s' : σ) (a : Option (Nat × Nat)),
    OSt goal g0 (π s) sm0 (sf s) → OJ goal g0 (π s) nx.th → col nx s = some (a, s') →
    OSt goal g0 (π s') sm0 (sf s') ∧ Fr (OT g0 goal) (π s) (π s') ∧ (∀ x, PL (sf s') x → PL (sf s) x) ∧
      ∀ r o, a = some (r, o) → OJ goal g0 (π s') (jmp0 o)

/-- `+kerf` of the monad. -/
def KerfOK (kf : NextL S → StateT σ Option (Nat × Nat)) : Prop :=
  ∀ (goal : CGoalL S) (g0 : Comp.Gen Map) (sm0 : Map SoftCall) (nx : NextL S) (s s' : σ) (x : Nat × Nat),
    OSt goal g0 (π s) sm0 (sf s) → OJ goal g0 (π s) nx.th → kf nx s = some (x, s') →
    OSt goal g0 (π s') sm0 (sf s') ∧ Fr (OT g0 goal) (π s) (π s') ∧ OJ goal g0 (π s') (jmp0 x.1)

/-- The tail of `%6` after the test's run for `%pick`. -/
def FinOK (fin : NextL S → Lazy S → StateT σ Option (NextL S)) : Prop :=
  ∀ (goal : CGoalL S) (g0 : Comp.Gen Map) (sm0 : Map SoftCall) (nc : NextL S) (lz : Lazy S) (s s' : σ) (nex : NextL S),
    OSt goal g0 (π s) sm0 (sf s) → OJ goal g0 (π s) nc.th → OLz goal g0 (π s) nc.laz (sf s) →
    OLz goal g0 (π s) lz (sf s) → fin nc lz s = some (nex, s') → OPost goal g0 (π s') nex sm0 (sf s')

end Specs

theorem colOK_S : ColOK (fun s : GenSf Map => s.g) (fun s => s.soft) (collapseLazyAtomLS (S := S)) := by
  intro goal g0 sm0 nx s s' a O J e
  obtain ⟨O', F, Q⟩ := O.trip (hr_collapseLazyAtomLS (T := OT g0 goal) (A := GEnt goal) g0.bo nx) ⟨J.1, O.fr.bo⟩ e
  obtain ⟨O'', hp⟩ := OSt.ask (fun M0 => Compiler.kcs_collapseLazyAtomLS (keptAsk_softAs M0) _) e O'
  refine ⟨O'', F, hp, fun r o ha => ?_⟩
  obtain ⟨j, ho⟩ := Q r o ha
  refine ⟨j, rfl, ?_⟩
  rcases ho with ho | ho
  · rw [ho]; exact J.2.2
  · exact Or.inr ho

theorem kerfOK_S : KerfOK (fun s : GenSf Map => s.g) (fun s => s.soft) (kerfS (S := S)) := by
  intro goal g0 sm0 nx s s' x O J e
  obtain ⟨O', F, JK⟩ := O.trip (hr_kerfS (T := OT g0 goal) (A := GEnt goal) nx) ⟨J.1, J.2.2⟩ e
  exact ⟨(OSt.ask (fun M0 => Compiler.kcs_kerfS (keptAsk_softAs M0) _) e O').1, F,
    oJ_new JK (by rw [kerfS_out e]; exact O.fr.bo)⟩

theorem kerfOK_M {sm : Map SoftCall} : KerfOK id (fun _ => sm) (kerf (Map := Map) (S := S)) := by
  intro goal g0 sm0 nx s s' x O J e
  obtain ⟨O', F, JK⟩ := O.trip (π := id) (hr_kerf (T := OT g0 goal) (A := GEnt goal) nx) ⟨J.1, J.2.2⟩ e
  exact ⟨O', F, oJ_new JK (by rw [kerf_out e]; exact O.fr.bo)⟩

theorem finOK_S : FinOK (fun s : GenSf Map => s.g) (fun s => s.soft) (finS (S := S)) := by
  intro goal g0 sm0 nc lz s s' nex O J L L1 e
  show OPost _ _ s'.g _ _ s'.soft
  unfold finS withSoft at e
  dsimp only at e
  split at e
  · rw [(liftS_run e).2]; exact post_copyL O J L L1 (liftS_run e).1
  · obtain ⟨o, s9, e9, e⟩ := sbind_some e
    obtain ⟨lz2, s10, e10, e⟩ := sbind_some e
    rw [(liftS_run e).2]
    exact o_hopShutCopy O J L L1 (liftS_run e9).1 ((qs_lazyShutS _ _).q _ _ _ e10)
      (fun k => by rw [softAs_step (fun M0 => Compiler.kcs_lazyShutS (keptAsk_softAs M0) _ _) e10 k, (liftS_run e9).2])
      (lazyShutS_lab e10) (liftS_run e).1

theorem finOK_M : FinOK id (fun _ => softNil) (finM (Map := Map) (S := S)) := by
  intro goal g0 sm0 nc lz s s' nex O J L L1 e
  unfold finM at e
  split at e
  · exact post_copyL O J L L1 e
  · obtain ⟨o, s9, e9, e⟩ := bind_some e
    obtain ⟨lz2, s10, e10, e⟩ := bind_some e
    exact o_hopShutCopy O J L L1 e9 ((qm_lazyShut _ _).q _ _ _ e10) (fun _ => rfl) (lazyShut_lab e10) e

/-! ## The cases over a lift -/

section Cases
variable {σ : Type} {π : σ → Comp.Gen Map} {sf : σ → Map SoftCall} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}

/-- **`%cons`**. -/
theorem post_consG (hl : LiftOK π sf lf) {cod : Bell → Option Bool} {rp rq : CGoalL S → List Nat → StateT σ Option (NextL S)}
    (hp : RunOK π sf rp) (hq : RunOK π sf rq) {p q : Nomm} {goal : CGoalL S} {region : List Nat} {s s' : σ}
    {nex : NextL S} (h : RG (π s)) (pre : RunPre goal (π s) (sf s))
    (e : consG lf cod rp rq p q goal region s = some (nex, s')) : OPost goal (π s) (π s') nex (sf s) (sf s') := by
  have O0 : OSt goal (π s) (π s) (sf s) (sf s) := OSt.start h pre
  unfold consG at e
  obtain ⟨goal', s1, e1, e⟩ := sbind_some e
  have G : OSt goal (π s) (π s1) (sf s) (sf s) ∧ OGoal goal (π s) (π s1) (sf s) goal' ∧ goal' ≠ CGoalL.done ∧
      sf s1 = sf s := by
    cases goal with
    | done =>
      dsimp only at e1
      obtain ⟨r, t1, f1, e1⟩ := sbind_some e1
      obtain ⟨o, t2, f2, e1⟩ := sbind_some e1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
      obtain ⟨O1, -⟩ := O0.quiet (QM.re'.q _ _ _ (hl.r f1))
      obtain ⟨O2, -, J2, h2⟩ := O1.emit rfl (fun j hj => by simp [finJumps] at hj) (hl.r f2)
      exact ⟨O2, ⟨oJ_new J2 h2, oLz_ofSure _⟩, nofun, (hl.m f2).trans (hl.m f1)⟩
    | next laz th =>
      dsimp only at e1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
      exact ⟨O0, oGoal_self h pre (OSt.start h pre), nofun, rfl⟩
    | pick z o =>
      dsimp only at e1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
      exact ⟨O0, oGoal_self h pre (OSt.start h pre), nofun, rfl⟩
  obtain ⟨O1, G1, nd, m1⟩ := G
  cases goal' with
  | done => exact absurd rfl nd
  | pick z o =>
    dsimp only at e
    obtain ⟨o', s2, e2, e⟩ := sbind_some e
    obtain ⟨n2, s3, e3, e⟩ := sbind_some e
    obtain ⟨n2', s4, e4, e⟩ := sbind_some e
    obtain ⟨n1, s5, e5, e⟩ := sbind_some e
    obtain ⟨O2, -, J2, h2⟩ := O1.emit rfl (fun j hj => by simp [finJumps] at hj) (hl.r e2)
    rw [hl.m e]
    exact o_twoRunCopy h O2 (oJ_new J2 h2) (oLz_ofSure _) (oLz_ofSure _) (Or.inr (hq.at e3 ((hl.m e2).trans m1)))
      (hl.r e4) (hp.at e5 (hl.m e4)) (hl.r e)
  | next laz th =>
    dsimp only at e
    obtain ⟨⟨hed, tel, o⟩, s2, e2, e⟩ := sbind_some e
    obtain ⟨nh, s3, e3, e⟩ := sbind_some e
    obtain ⟨n2, s4, e4, e⟩ := sbind_some e
    obtain ⟨n2', s5, e5, e⟩ := sbind_some e
    obtain ⟨n1, s6, e6, e⟩ := sbind_some e
    obtain ⟨J1, L1⟩ := G1
    have e2' := hl.r e2
    obtain ⟨O2, F2, Jo⟩ := O1.trip (π := id) (hr_splitL (T := OT (π s) goal) (A := GEnt goal) ⟨laz, th⟩)
      ⟨J1.1, J1.2.2⟩ e2'
    have ho : (π s).bo ≤ o := by rw [show o = (π s1).bo from splitL_o e2']; exact O1.fr.bo
    have LL := splitL_lab e2' (labs_iff.mp (L1.le F2.bo))
    obtain ⟨O3, F3, J3, L3⟩ := o_pastL O2 (oJ_new Jo ho) (oLz_of LL.1) (hl.r e3)
    rw [hl.m e]
    exact o_twoRunCopy h O3 J3 ((oLz_of LL.2).le F3.bo) L3 (Or.inr (hq.at e4 ((hl.m e3).trans ((hl.m e2).trans m1))))
      (hl.r e5) (hp.at e6 (hl.m e5)) (hl.r e)

/-- **`%3`**. -/
theorem post_n3G (hl : LiftOK π sf lf) {col : NextL S → StateT σ Option (Option (Nat × Nat))} (hc : ColOK π sf col)
    {rp : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : RunOK π sf rp) {goal : CGoalL S} {region : List Nat}
    {s s' : σ} {nex : NextL S} (h : RG (π s)) (pre : RunPre goal (π s) (sf s))
    (e : n3G lf col rp goal region s = some (nex, s')) : OPost goal (π s) (π s') nex (sf s) (sf s') := by
  have O0 : OSt goal (π s) (π s) (sf s) (sf s) := OSt.start h pre
  have G0 := oGoal_self h pre (OSt.start h pre)
  have tail : ∀ {s1 s2 s3 : σ} {a b : Jmp} {r oc : Nat} {sm1 : Map SoftCall}, OSt goal (π s) (π s1) (sf s) sm1 →
      sf s1 = sm1 → OJ goal (π s) (π s1) a →
      OJ goal (π s) (π s1) b → lf re s1 = some (r, s2) →
      lf (emit ⟨[], [], Termin.clq r a b⟩) s2 = some (oc, s3) →
      rp (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region s3 = some (nex, s') →
      OPost goal (π s) (π s') nex (sf s) (sf s') := by
    intro s1 s2 s3 a b r oc sm1 O1 m1 Ja Jb e1 e2 e3
    obtain ⟨O2, F2⟩ := O1.quiet (QM.re'.q _ _ _ (hl.r e1))
    exact o_emitRun hp h O2 rfl (by exact oJ_two (Ja.fr F2) (Jb.fr F2)) (hl.r e2) e3
      (((hl.m e2).trans (hl.m e1)).trans m1)
  unfold n3G at e
  cases goal with
  | next laz th =>
    dsimp only at e
    split at e
    · exact (O0.sub h (hp.at e rfl) G0).1
    · obtain ⟨a, s1, e1, e⟩ := sbind_some e
      obtain ⟨O1, F1, -, Ha⟩ := hc _ _ _ ⟨laz, th⟩ _ _ _ O0 G0.1 e1
      rcases a with _ | ⟨r, o⟩
      · cases e
      · dsimp only at e
        obtain ⟨⟨z, o'⟩, s2, e2, e⟩ := sbind_some e
        obtain ⟨r', s3, e3, e⟩ := sbind_some e
        obtain ⟨oc, s4, e4, e⟩ := sbind_some e
        have Jo := Ha r o rfl
        have e2' := hl.r e2
        obtain ⟨O2, F2, Jz, Jo'⟩ := O1.trip (π := id) (hr_forl (T := OT (π s) _) (A := GEnt _) r o) ⟨Jo.1, Jo.2.2⟩ e2'
        have hz := forl_lab e2'
        exact tail O2 (hl.m e2) (oJ_new Jz (Nat.le_trans O1.fr.bo hz.1)) (oJ_new Jo' (Nat.le_trans O1.fr.bo hz.2)) e3 e4 e
  | pick z o =>
    dsimp only at e
    obtain ⟨r, s1, e1, e⟩ := sbind_some e
    obtain ⟨oc, s2, e2, e⟩ := sbind_some e
    exact tail O0 rfl G0.1 G0.2 e1 e2 e
  | done =>
    dsimp only at e
    obtain ⟨⟨o0, o1⟩, s1, e1, e⟩ := sbind_some e
    obtain ⟨r, s2, e2, e⟩ := sbind_some e
    obtain ⟨oc, s3, e3, e⟩ := sbind_some e
    have e1' := hl.r e1
    obtain ⟨O1, -, -, J0, J1⟩ := O0.trip (π := id) (hr_doneBlocks (T := OT (π s) CGoalL.done) (A := GEnt CGoalL.done)
      (P := fun _ => True) (fun _ _ _ _ => trivial)) trivial e1'
    have hb := doneBlocks_lab e1'
    exact tail O1 (hl.m e1) (oJ_new J0 hb.1) (oJ_new J1 hb.2) e2 e3 e

/-- **`%4`**. -/
theorem post_n4G (hl : LiftOK π sf lf) {col : NextL S → StateT σ Option (Option (Nat × Nat))} (hc : ColOK π sf col)
    {rp : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : RunOK π sf rp) {goal : CGoalL S} {region : List Nat}
    {s s' : σ} {nex : NextL S} (h : RG (π s)) (pre : RunPre goal (π s) (sf s))
    (e : n4G lf col rp goal region s = some (nex, s')) : OPost goal (π s) (π s') nex (sf s) (sf s') := by
  have O0 : OSt goal (π s) (π s) (sf s) (sf s) := OSt.start h pre
  have G0 := oGoal_self h pre (OSt.start h pre)
  unfold n4G at e
  cases goal with
  | done =>
    dsimp only at e
    obtain ⟨pro, s1, e1, e⟩ := sbind_some e
    obtain ⟨arg, s2, e2, e⟩ := sbind_some e
    obtain ⟨oc, s3, e3, e⟩ := sbind_some e
    obtain ⟨O1, -⟩ := O0.quiet (QM.re'.q _ _ _ (hl.r e1))
    obtain ⟨O2, -⟩ := O1.quiet (QM.re'.q _ _ _ (hl.r e2))
    exact o_emitRun hp h O2 rfl (fun j hj => by simp [finJumps] at hj) (hl.r e3) e (by rw [hl.m e3, hl.m e2, hl.m e1])
  | pick z o =>
    dsimp only at e
    obtain ⟨pro, s1, e1, e⟩ := sbind_some e
    obtain ⟨arg, s2, e2, e⟩ := sbind_some e
    obtain ⟨oc, s3, e3, e⟩ := sbind_some e
    obtain ⟨O1, F1⟩ := O0.quiet (QM.re'.q _ _ _ (hl.r e1))
    obtain ⟨O2, F2⟩ := O1.quiet (QM.re'.q _ _ _ (hl.r e2))
    exact o_emitRun hp h O2 rfl (by exact oJ_two ((G0.1.fr F1).fr F2) ((G0.2.fr F1).fr F2)) (hl.r e3) e
      (by rw [hl.m e3, hl.m e2, hl.m e1])
  | next laz th =>
    dsimp only at e
    obtain ⟨a, s1, e1, e⟩ := sbind_some e
    obtain ⟨⟨pro, th'⟩, s2, e2, e⟩ := sbind_some e
    obtain ⟨arg, s3, e3, e⟩ := sbind_some e
    obtain ⟨oc, s4, e4, e⟩ := sbind_some e
    obtain ⟨O1, F1, -, Ha⟩ := hc _ _ _ ⟨laz, th⟩ _ _ _ O0 G0.1 e1
    have M : OSt (CGoalL.next laz th) (π s) (π s2) (sf s) (sf s1) ∧ OJ (CGoalL.next laz th) (π s) (π s2) (jmp0 th') ∧
        sf s2 = sf s1 := by
      rcases a with _ | x
      · dsimp only at e2
        obtain ⟨r, t1, f1, e2⟩ := sbind_some e2
        obtain ⟨O2, F2⟩ := O1.quiet (QM.re'.q _ _ _ (hl.r f1))
        split at e2
        · obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          exact ⟨O2, oJ_jmp0 ((G0.1.fr F1).fr F2), hl.m f1⟩
        · cases e2
      · dsimp only at e2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
        exact ⟨O1, Ha _ _ rfl, rfl⟩
    obtain ⟨O2, J2, M2⟩ := M
    obtain ⟨O3, F3⟩ := O2.quiet (QM.re'.q _ _ _ (hl.r e3))
    exact o_emitRun hp h O3 rfl (fun j hj => by rw [finJumps_hop _ hj]; exact J2.fr F3) (hl.r e4) e
      (by rw [hl.m e4, hl.m e3]; exact M2)

/-- **`%5`**. -/
theorem post_n5G (hl : LiftOK π sf lf) {cod : Bell → Option Bool} {col : NextL S → StateT σ Option (Option (Nat × Nat))}
    (hc : ColOK π sf col) {rp rq : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : RunOK π sf rp) (hq : RunOK π sf rq)
    {p : Nomm} {goal : CGoalL S} {region : List Nat} {s s' : σ} {nex : NextL S} (h : RG (π s))
    (pre : RunPre goal (π s) (sf s)) (e : n5G lf cod col rp rq p goal region s = some (nex, s')) :
    OPost goal (π s) (π s') nex (sf s) (sf s') := by
  have O0 : OSt goal (π s) (π s) (sf s) (sf s) := OSt.start h pre
  unfold n5G at e
  obtain ⟨rp', s1, e1, e⟩ := sbind_some e
  obtain ⟨rq', s2, e2, e⟩ := sbind_some e
  obtain ⟨o, s3, e3, e⟩ := sbind_some e
  obtain ⟨nq, s4, e4, e⟩ := sbind_some e
  obtain ⟨nq', s5, e5, e⟩ := sbind_some e
  obtain ⟨np, s6, e6, e⟩ := sbind_some e
  obtain ⟨O1, F1⟩ := O0.quiet (QM.re'.q _ _ _ (hl.r e1))
  obtain ⟨O2, F2⟩ := O1.quiet (QM.re'.q _ _ _ (hl.r e2))
  have G2 := oGoal_self h pre O2
  have m2 : sf s2 = sf s := by rw [hl.m e2, hl.m e1]
  have M : OSt goal (π s) (π s3) (sf s) (sf s3) ∧ OJ goal (π s) (π s3) (jmp0 o) := by
    cases goal with
    | pick z o0 =>
      dsimp only at e3
      obtain ⟨O3, -, J3, h3⟩ := O2.emit rfl (by exact oJ_two G2.1 G2.2) (hl.r e3)
      exact ⟨O3.eqm ((hl.m e3).trans m2), oJ_new J3 h3⟩
    | done =>
      dsimp only at e3
      obtain ⟨⟨o0, o1⟩, t1, f1, e3⟩ := sbind_some e3
      have f1' := hl.r f1
      obtain ⟨O3, -, -, J0, J1⟩ := O2.trip (π := id) (hr_doneBlocks (T := OT (π s) CGoalL.done) (A := GEnt CGoalL.done)
        (P := fun _ => True) (fun _ _ _ _ => trivial)) trivial f1'
      have hb := doneBlocks_lab f1'
      have K0 : OJ (CGoalL.done : CGoalL S) (π s) (π t1) (jmp0 o0) := oJ_new J0 (Nat.le_trans O2.fr.bo hb.1)
      have K1 : OJ (CGoalL.done : CGoalL S) (π s) (π t1) (jmp0 o1) := oJ_new J1 (Nat.le_trans O2.fr.bo hb.2)
      obtain ⟨O4, -, J4, h4⟩ := O3.emit rfl (by exact oJ_two K0 K1) (hl.r e3)
      exact ⟨O4.eqm ((hl.m e3).trans ((hl.m f1).trans m2)), oJ_new J4 h4⟩
    | next laz th =>
      dsimp only at e3
      obtain ⟨a, t1, f1, e3⟩ := sbind_some e3
      obtain ⟨O3, F3, -, Ha⟩ := hc _ _ _ ⟨laz, th⟩ _ _ _ (O2.eqm m2) G2.1 f1
      rcases a with _ | ⟨r, o0⟩
      · dsimp only at e3
        split at e3
        · obtain ⟨O4, -, J4, h4⟩ := O3.emit rfl (fun j hj => by rw [finJumps_hop _ hj]; exact oJ_jmp0 (G2.1.fr F3))
            (hl.r e3)
          exact ⟨O4.eqm (hl.m e3), oJ_new J4 h4⟩
        · cases e3
      · dsimp only at e3
        obtain ⟨⟨z, o'⟩, t2, f2, e3⟩ := sbind_some e3
        have Jo := Ha r o0 rfl
        have f2' := hl.r f2
        obtain ⟨O4, -, Jz, Jo'⟩ := O3.trip (π := id) (hr_forl (T := OT (π s) _) (A := GEnt _) r o0) ⟨Jo.1, Jo.2.2⟩ f2'
        have hz := forl_lab f2'
        have K0 : OJ (CGoalL.next laz th) (π s) (π t2) (jmp0 z) := oJ_new Jz (Nat.le_trans O3.fr.bo hz.1)
        have K1 : OJ (CGoalL.next laz th) (π s) (π t2) (jmp0 o') := oJ_new Jo' (Nat.le_trans O3.fr.bo hz.2)
        obtain ⟨O5, -, J5, h5⟩ := O4.emit rfl (by exact oJ_two K0 K1) (hl.r e3)
        exact ⟨O5.eqm ((hl.m e3).trans (hl.m f2)), oJ_new J5 h5⟩
  obtain ⟨O3, J3⟩ := M
  rw [hl.m e]
  exact o_twoRunCopy h O3 J3 (oLz_ofSure _) (oLz_ofSure _) (Or.inr (hq.at e4 rfl)) (hl.r e5)
    (hp.at e6 (hl.m e5)) (hl.r e)

/-- **`%6` for a goal that is not `%next`**: the two branch runs pass the goal through, their hops,
`+past-fork`, the test's run for `%pick`, the monad's tail. -/
theorem post_n6G (hl : LiftOK π sf lf) {cod : Bell → Option Bool} {fin : NextL S → Lazy S → StateT σ Option (NextL S)}
    (hf : FinOK π sf fin) {rp rq rr : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : RunOK π sf rp)
    (hq : RunOK π sf rq) (hr : RunOK π sf rr) {p : Nomm} {goal : CGoalL S} {region : List Nat} {s s' : σ} {nex : NextL S}
    (h : RG (π s)) (pre : RunPre goal (π s) (sf s)) (e : n6G lf cod fin rp rq rr p goal region s = some (nex, s')) :
    OPost goal (π s) (π s') nex (sf s) (sf s') := by
  have O0 : OSt goal (π s) (π s) (sf s) (sf s) := OSt.start h pre
  unfold n6G at e
  obtain ⟨n1, s1, e1, e⟩ := sbind_some e
  obtain ⟨n0, s2, e2, e⟩ := sbind_some e
  obtain ⟨yes, s3, e3, e⟩ := sbind_some e
  obtain ⟨nuh, s4, e4, e⟩ := sbind_some e
  obtain ⟨u1, s5, e5, e⟩ := sbind_some e
  obtain ⟨u2, s6, e6, e⟩ := sbind_some e
  split at e
  · cases e
  split at e
  · cases e
  obtain ⟨lz, s7, e7, e⟩ := sbind_some e
  obtain ⟨nc, s8, e8, e⟩ := sbind_some e
  obtain ⟨P1, F1, -⟩ := O0.sub h (hr.at e1 rfl) (oGoal_self h pre (OSt.start h pre))
  obtain ⟨P0, F2, G2⟩ := P1.st.sub h (hq.at e2 rfl) (oGoal_self h pre P1.st)
  have e3' := hl.r e3
  have e4' := hl.r e4
  obtain ⟨O3, F3, J3, h3⟩ := P0.st.emit rfl (fun j hj => by rw [finJumps_hop _ hj]; exact P0.j) e3'
  obtain ⟨O4, F4, J4, h4⟩ := O3.emit rfl (fun j hj => by rw [finJumps_hop _ hj]; exact (P1.j.fr F2).fr F3) e4'
  obtain ⟨O5, F5⟩ := O4.quiet ((QM.setTag' _ _).q _ _ _ (hl.r e5))
  obtain ⟨O6, F6⟩ := O5.quiet ((QM.setTag' _ _).q _ _ _ (hl.r e6))
  obtain ⟨hpf, hs7⟩ := liftO_eq (hl.r e7)
  have b46 : (π s4).bo ≤ (π s7).bo := by rw [hs7]; exact Nat.le_trans F5.bo F6.bo
  obtain ⟨hy0, hg3⟩ := emit_lab e3'
  obtain ⟨hn0, hg4⟩ := emit_lab e4'
  have b3 : (π s3).bo = (π s2).bo + 1 := by rw [hg3, emitted_bo]
  have b4 : (π s4).bo = (π s3).bo + 1 := by rw [hg4, emitted_bo]
  have b34 := F4.bo
  have h1 : 1 ≤ (π s).bo := h.rk.1
  have O7 : OSt goal (π s) (π s7) (sf s) (sf s2) := by rw [hs7]; exact O6
  have F47 : Fr (OT (π s) goal) (π s4) (π s7) := by rw [hs7]; exact F5.trans F6
  have LF : OLz goal (π s) (π s7) lz (sf s2) := by
    refine oLz_of (pastFork_lab (Q := fun y => 1 ≤ y ∧ y < (π s7).bo ∧ ((π s).bo ≤ y ∨ GEnt goal y) ∧ ¬ PL (sf s2) y) hpf
      fun x hx => ?_)
    simp only [entries, bondEntries, forkEntries, List.mem_append, List.mem_cons, List.nil_append, List.append_nil,
      List.not_mem_nil, or_false] at hx
    have L0 := labs_iff.mp (P0.lz.le (Nat.le_trans (Nat.le_trans F3.bo F4.bo) b46))
    have L1 := labs_iff.mp (P1.lz.grow G2 (Nat.le_trans (Nat.le_trans (Nat.le_trans F2.bo F3.bo) F4.bo) b46))
    rcases hx with (rfl | hx) | (rfl | hx)
    · exact ⟨by omega, by omega, Or.inl h3, fun hp => by have := P0.st.plb hp; omega⟩
    · exact L0 x hx
    · exact ⟨by omega, by omega, Or.inl (by omega), fun hp => by have := O3.plb hp; omega⟩
    · exact L1 x hx
  obtain ⟨PC, F8, G8⟩ := O7.sub h (hp.at e8 (by rw [hl.m e7, hl.m e6, hl.m e5, hl.m e4, hl.m e3]))
    ⟨(oJ_new J3 h3).fr (F4.trans F47), (oJ_new J4 h4).fr F47⟩
  exact hf _ _ _ _ _ _ _ _ PC.st PC.j PC.lz (LF.grow G8 F8.bo) e

/-- **`%7`**: the second run's goal is what the first hands on. -/
theorem post_n7 {rp rq : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : RunOK π sf rp) (hq : RunOK π sf rq)
    {goal : CGoalL S} {region : List Nat} {s s1 s' : σ} {nex1 nex : NextL S} (h : RG (π s)) (pre : RunPre goal (π s) (sf s))
    (e1 : rq goal region s = some (nex1, s1)) (e : rp nex1.goal region s1 = some (nex, s')) :
    OPost goal (π s) (π s') nex (sf s) (sf s') := by
  obtain ⟨P1, -, -⟩ := (OSt.start h pre).sub h (hq.at e1 rfl) (oGoal_self h pre (OSt.start h pre))
  exact (P1.st.sub h (hp.at e rfl) (show OGoal goal _ _ (sf s1) (CGoalL.next nex1.laz nex1.th) from
    ⟨P1.j, P1.lz⟩)).1

/-- **`%10`**. -/
theorem post_n10G (hl : LiftOK π sf lf) {cod : Bell → Option Bool} {rv rq : CGoalL S → List Nat → StateT σ Option (NextL S)}
    (hv : RunOK π sf rv) (hq : RunOK π sf rq) {a : Nat} {v q : Nomm} {goal : CGoalL S} {region : List Nat} {s s' : σ}
    {nex : NextL S} (h : RG (π s)) (pre : RunPre goal (π s) (sf s))
    (e : n10G lf cod rv rq a v q goal region s = some (nex, s')) : OPost goal (π s) (π s') nex (sf s) (sf s') := by
  unfold n10G at e
  obtain ⟨nx, s1, e1, e⟩ := sbind_some e
  obtain ⟨⟨don, rec, o⟩, s2, e2, e⟩ := sbind_some e
  obtain ⟨nR, s3, e3, e⟩ := sbind_some e
  obtain ⟨nD, s4, e4, e⟩ := sbind_some e
  obtain ⟨nD', s5, e5, e⟩ := sbind_some e
  obtain ⟨nRc, s6, e6, e⟩ := sbind_some e
  obtain ⟨O1, F1, J1, L1⟩ := o_simpleNextL h pre (OSt.start h pre) (hl.r e1)
  have e2' := hl.r e2
  obtain ⟨O2, F2, Jo⟩ := O1.trip (π := id) (hr_intoL (T := OT (π s) goal) (A := GEnt goal) nx a) ⟨J1.1, J1.2.2⟩ e2'
  have ho : (π s).bo ≤ o := by rw [show o = (π s1).bo from intoL_o e2']; exact O1.fr.bo
  have LL := intoL_lab e2' (labs_iff.mp (L1.le F2.bo))
  obtain ⟨O3, F3, J3, L3⟩ := o_pastL O2 (oJ_new Jo ho) (oLz_of LL.2) (hl.r e3)
  rw [hl.m e]
  exact o_twoRunCopy h O3 J3 ((oLz_of LL.1).le F3.bo) L3 (Or.inr (hv.at e4 (by rw [hl.m e3, hl.m e2, hl.m e1])))
    (hl.r e5) (hq.at e6 (hl.m e5)) (hl.r e)

/-- **`%11` static**. -/
theorem post_n11sG (hl : LiftOK π sf lf) {snd : Nomm → NeedOrd → Bool} {rq : CGoalL S → List Nat → StateT σ Option (NextL S)}
    (hq : RunOK π sf rq) {tag : Nat} {q : Nomm} {body : Noun} {goal : CGoalL S} {region : List Nat} {s s' : σ}
    {nex : NextL S} (h : RG (π s)) (pre : RunPre goal (π s) (sf s))
    (e : n11sG lf snd rq tag q body goal region s = some (nex, s')) : OPost goal (π s) (π s') nex (sf s) (sf s') := by
  unfold n11sG at e
  split at e
  · exact ((OSt.start h pre).sub h (hq.at e rfl) (oGoal_self h pre (OSt.start h pre))).1
  · obtain ⟨nx, s1, e1, e⟩ := sbind_some e
    obtain ⟨nx', s2, e2, e⟩ := sbind_some e
    obtain ⟨epil, s3, e3, e⟩ := sbind_some e
    obtain ⟨nF, s4, e4, e⟩ := sbind_some e
    obtain ⟨nF2, s5, e5, e⟩ := sbind_some e
    obtain ⟨prol, s6, e6, e⟩ := sbind_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨O3, J3, L3, -⟩ := o_hintHead h pre (OSt.start h pre) (hl.r e1) (hl.r e2) (Quiet.refl _) (hl.r e3)
    obtain ⟨O6, J6, L6, -⟩ := o_hintMid h O3 J3 L3 (hq.at e4 (by rw [hl.m e3, hl.m e2, hl.m e1])) (hl.r e5) (hl.r e6)
    rw [show sf s6 = sf s4 by rw [hl.m e6, hl.m e5]]
    exact ⟨O6, J6, L6⟩

/-- **`%11` dynamic**. -/
theorem post_n11dG (hl : LiftOK π sf lf) {cod : Bell → Option Bool} {snd : Nomm → NeedOrd → Bool}
    {rh rq : CGoalL S → List Nat → StateT σ Option (NextL S)} (hh : RunOK π sf rh) (hq : RunOK π sf rq) {tag : Nat}
    {hn q : Nomm} {body : Noun} {goal : CGoalL S} {region : List Nat} {s s' : σ} {nex : NextL S} (h : RG (π s))
    (pre : RunPre goal (π s) (sf s)) (e : n11dG lf cod snd rh rq tag hn q body goal region s = some (nex, s')) :
    OPost goal (π s) (π s') nex (sf s) (sf s') := by
  unfold n11dG at e
  split at e
  · obtain ⟨nF, s1, e1, e⟩ := sbind_some e
    obtain ⟨P1, -, -⟩ := (OSt.start h pre).sub h (hq.at e1 rfl) (oGoal_self h pre (OSt.start h pre))
    split at e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact P1
    · obtain ⟨nF', s2, e2, e⟩ := sbind_some e
      obtain ⟨nT, s3, e3, e⟩ := sbind_some e
      rw [hl.m e]
      exact o_twoRunCopy (nexF := nF) (L1 := nF.laz) (th1 := nF.th) h P1.st P1.j P1.lz (oLz_ofSure Sure.bunt)
        (Or.inl ⟨rfl, rfl, rfl⟩) (hl.r e2) (hh.at e3 (hl.m e2)) (hl.r e)
  · obtain ⟨nx, s1, e1, e⟩ := sbind_some e
    obtain ⟨nx', s2, e2, e⟩ := sbind_some e
    obtain ⟨toke, s3, e3, e⟩ := sbind_some e
    obtain ⟨epil, s4, e4, e⟩ := sbind_some e
    obtain ⟨nF, s5, e5, e⟩ := sbind_some e
    obtain ⟨nF2, s6, e6, e⟩ := sbind_some e
    obtain ⟨prol, s7, e7, e⟩ := sbind_some e
    obtain ⟨nT, s8, e8, e⟩ := sbind_some e
    obtain ⟨O4, J4, L4, -⟩ := o_hintHead h pre (OSt.start h pre) (hl.r e1) (hl.r e2) (QM.re'.q _ _ _ (hl.r e3))
      (hl.r e4)
    obtain ⟨O7, J7, L7, -⟩ := o_hintMid h O4 J4 L4 (hq.at e5 (by rw [hl.m e4, hl.m e3, hl.m e2, hl.m e1]))
      (hl.r e6) (hl.r e7)
    obtain ⟨P8, F8, G8⟩ := O7.sub h (hh.at e8 (by rw [hl.m e7, hl.m e6])) ⟨J7, oLz_ofSure _⟩
    rw [hl.m e]
    exact post_copyL P8.st P8.j P8.lz (L7.grow G8 F8.bo) (hl.r e)

/-- **`%12`**. -/
theorem post_n12G (hl : LiftOK π sf lf) {cod : Bell → Option Bool} {kf : NextL S → StateT σ Option (Nat × Nat)}
    (hk : KerfOK π sf kf) {rp rq : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : RunOK π sf rp) (hq : RunOK π sf rq)
    {p : Nomm} {goal : CGoalL S} {region : List Nat} {s s' : σ} {nex : NextL S} (h : RG (π s))
    (pre : RunPre goal (π s) (sf s)) (e : n12G lf cod kf rp rq p goal region s = some (nex, s')) :
    OPost goal (π s) (π s') nex (sf s) (sf s') := by
  unfold n12G at e
  obtain ⟨nx, s1, e1, e⟩ := sbind_some e
  obtain ⟨⟨out, pro⟩, s2, e2, e⟩ := sbind_some e
  obtain ⟨rP, s3, e3, e⟩ := sbind_some e
  obtain ⟨rR, s4, e4, e⟩ := sbind_some e
  obtain ⟨oS, s5, e5, e⟩ := sbind_some e
  obtain ⟨nP, s6, e6, e⟩ := sbind_some e
  obtain ⟨nP', s7, e7, e⟩ := sbind_some e
  obtain ⟨nR, s8, e8, e⟩ := sbind_some e
  obtain ⟨O1, F1, J1, L1⟩ := o_simpleNextL h pre (OSt.start h pre) (hl.r e1)
  obtain ⟨O2, F2, J2⟩ := hk _ _ _ _ _ _ _ (O1.eqm (hl.m e1)) J1 e2
  obtain ⟨O3, F3⟩ := O2.quiet (QM.re'.q _ _ _ (hl.r e3))
  obtain ⟨O4, F4⟩ := O3.quiet (QM.re'.q _ _ _ (hl.r e4))
  obtain ⟨O5, -, J5, h5⟩ := O4.emit rfl (fun j hj => by rw [finJumps_hop _ hj]; exact (J2.fr F3).fr F4) (hl.r e5)
  rw [hl.m e]
  exact o_twoRunCopy h O5 (oJ_new J5 h5) (oLz_ofSure _) (oLz_ofSure _)
    (Or.inr (hq.at e6 (by rw [hl.m e5, hl.m e4, hl.m e3]))) (hl.r e7) (hp.at e8 (hl.m e7)) (hl.r e)

end Cases

/-! ## `%0`, `%1`, `%mean` -/

theorem post_bombL {goal : CGoalL S} {g0 g g' : Comp.Gen Map} {miss : Option Nat} {nex : NextL S} (O : OSt goal g0 g sm0 sm)
    (e : (bombL miss : CM Map (NextL S)) g = some (nex, g')) : OPost goal g0 g' nex sm0 sm := by
  unfold bombL at e
  obtain ⟨o, g1, e1, e⟩ := bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  obtain ⟨O1, -, J1, h1⟩ := O.emit rfl (fun j hj => by simp [finJumps] at hj) e1
  exact ⟨O1, oJ_new J1 h1, oLz_ofSure _⟩

theorem medeL_o {th : Jmp} {som : Noun} {laz : Lazy S} {g g' : Comp.Gen Map} {o : Nat}
    (e : (medeL th som laz : CM Map Nat) g = some (o, g')) : o = g.bo := by
  unfold medeL at e
  obtain ⟨o1, g1, e1, e⟩ := bind_some e
  obtain ⟨g2, g3, e2, e⟩ := bind_some e
  have ho := (emit_lab e1).1
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact ho
  · obtain ⟨u, g4, e4, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact ho

theorem medeLS_o {th : Jmp} {som : Noun} {laz : Lazy S} {s s' : GenSf Map} {o : Nat}
    (e : (medeLS th som laz : CMS Map Nat) s = some (o, s')) : o = s.g.bo := by
  unfold medeLS at e
  obtain ⟨o1, s1, e1, e⟩ := sbind_some e
  obtain ⟨t, s2, e2, e⟩ := sbind_some e
  have ho := (emit_lab (liftS_run e1).1).1
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact ho
  · obtain ⟨u, s4, e4, e⟩ := sbind_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact ho

/-- **`%0`** (`+run`'s text in `runLC`, for both runs). -/
theorem post_runLC0 {env : CallEnv} {sup : Option Nomm} {ax : Nat} {goal : CGoalL S} {region : List Nat}
    {g g' : Comp.Gen Map} {nex : NextL S} (h : RG g) (pre : RunPre goal g sm)
    (e : (runLC env sup (Nomm.n0 ax) goal region : CM Map (NextL S)) g = some (nex, g')) : OPost goal g g' nex sm sm := by
  have O0 : OSt goal g g sm sm := OSt.start h pre
  simp only [runLC, runLCG, runLCX] at e
  split at e
  · exact post_bombL O0 e
  · obtain ⟨nx, g1, e1, e⟩ := bind_some e
    obtain ⟨O1, F1, J1, L1⟩ := o_simpleNextL h pre O0 e1
    split at e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact ⟨O1, J1, L1⟩
    · rcases hf : fromL ax nx.laz with _ | laz <;> rw [hf] at e
      · cases e
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        exact ⟨O1, J1, oLz_of (fromL_lab hf (labs_iff.mp L1))⟩

/-- **`%1`** (`+run`'s text in `runLC`, `+mede` for `%next`). -/
theorem post_runLC1 {env : CallEnv} {sup : Option Nomm} {k : Noun} {goal : CGoalL S} {region : List Nat}
    {g g' : Comp.Gen Map} {nex : NextL S} (h : RG g) (pre : RunPre goal g sm)
    (e : (runLC env sup (Nomm.n1 k) goal region : CM Map (NextL S)) g = some (nex, g')) : OPost goal g g' nex sm sm := by
  have O0 : OSt goal g g sm sm := OSt.start h pre
  have G0 := oGoal_self h pre (OSt.start h pre)
  cases goal with
  | done =>
    simp only [runLC, runLCG, runLCX] at e
    obtain ⟨r, g1, e1, e⟩ := bind_some e
    obtain ⟨o, g2, e2, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨O1, -⟩ := O0.quiet (QM.re'.q _ _ _ e1)
    obtain ⟨O2, -, J2, h2⟩ := O1.emit rfl (fun j hj => by simp [finJumps] at hj) e2
    exact ⟨O2, oJ_new J2 h2, oLz_ofSure _⟩
  | pick z o =>
    simp only [runLC, runLCG, runLCX] at e
    split at e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact ⟨O0, G0.1, oLz_ofSure _⟩
    · split at e
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact ⟨O0, G0.2, oLz_ofSure _⟩
      · exact post_bombL O0 e
  | next laz th =>
    simp only [runLC, runLCG, runLCX] at e
    obtain ⟨o, g1, e1, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨O1, -, J1⟩ := O0.trip (π := id) (hr_medeL (T := OT g _) (A := GEnt _) th k laz) ⟨G0.1.1, G0.1.2.2⟩ e1
    exact ⟨O1, oJ_new J1 (Nat.le_of_eq (medeL_o e1).symm), oLz_ofSure _⟩

/-- **`%1` on `%next` with soft calls** (`medeLS`). -/
theorem post_medeLS {laz : Lazy S} {th : Jmp} {k : Noun} {s s' : GenSf Map} {nex : NextL S} (h : RG s.g)
    (pre : RunPre (CGoalL.next laz th) s.g s.soft)
    (e : (do let o ← medeLS th k laz; pure (⟨ofSure Sure.bunt, jmp0 o⟩ : NextL S) : CMS Map (NextL S)) s =
      some (nex, s')) : OPost (CGoalL.next laz th) s.g s'.g nex s.soft s'.soft := by
  have O0 : OSt (CGoalL.next laz th) s.g s.g s.soft s.soft := OSt.start h pre
  have G0 := oGoal_self h pre (OSt.start h pre)
  obtain ⟨o, s1, e1, e⟩ := sbind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  obtain ⟨O1, -, J1⟩ := O0.trip (π := fun s : GenSf Map => s.g) (hr_medeLS (T := OT s.g _) (A := GEnt _) th k laz)
    ⟨G0.1.1, G0.1.2.2⟩ e1
  exact ⟨(OSt.ask (fun M0 => Compiler.kcs_medeLS (keptAsk_softAs M0) _ _ _) e1 O1).1,
    oJ_new J1 (Nat.le_of_eq (medeLS_o e1).symm), oLz_ofSure _⟩

/-- **`%mean` with soft calls** (`meanS`): the hint's head and middle, the trap's argument (a soft
call of kind `%mean`: `+soft-new`, `+soft-bond`, unless `+sound`; the entry at the prologue, its
epilogue old: track O18), the trap's run, `+copy`. -/
theorem post_meanS {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {region : List Nat}
    {rp rq : CGoalL S → List Nat → CMS Map (NextL S)} (hp : RunOK (fun s : GenSf Map => s.g) (fun s => s.soft) rp)
    (hq : RunOK (fun s : GenSf Map => s.g) (fun s => s.soft) rq) {p : Nomm} {b : Bell} {q : Nomm} {body : Noun} {k : Option Noun}
    {goal : CGoalL S} {s s' : GenSf Map} {nex : NextL S} (h : RG s.g) (pre : RunPre goal s.g s.soft)
    (e : meanS env snd region rp rq p b q body k goal s = some (nex, s')) : OPost goal s.g s'.g nex s.soft s'.soft := by
  have O0 : OSt goal s.g s.g s.soft s.soft := OSt.start h pre
  unfold meanS at e
  rcases hb : meanBNed env b k with _ | bNed <;> rw [hb] at e
  · cases e
  · dsimp only at e
    obtain ⟨subNed, s1, e1, e⟩ := sbind_some e
    obtain ⟨nx, s2, e2, e⟩ := sbind_some e
    obtain ⟨nx', s3, e3, e⟩ := sbind_some e
    obtain ⟨epil, s4, e4, e⟩ := sbind_some e
    obtain ⟨nF, s5, e5, e⟩ := sbind_some e
    obtain ⟨nF2, s6, e6, e⟩ := sbind_some e
    obtain ⟨prol, s7, e7, e⟩ := sbind_some e
    obtain ⟨nA, s8, e8, e⟩ := sbind_some e
    obtain ⟨nT, s9, e9, e⟩ := sbind_some e
    obtain ⟨O1, -⟩ := O0.liftQ (kdl_qm_needOrd _) e1
    obtain ⟨O4, J4, L4, h4⟩ := o_hintHead h pre O1 (liftS_run e2).1 (liftS_run e3).1 (Quiet.refl _) (liftS_run e4).1
    have m4 : s4.soft = s.soft := by rw [(liftS_run e4).2, (liftS_run e3).2, (liftS_run e2).2, (liftS_run e1).2]
    have b4 : s4.g.bo = epil + 1 := by
      obtain ⟨ho, hg⟩ := emit_lab (liftS_run e4).1; rw [hg, emitted_bo, ho]
    obtain ⟨O7, J7, L7, G7, hf7, hk7, hp7, hl7⟩ := o_hintMid h O4 J4 L4 (hq.at e5 m4) (liftS_run e6).1 (liftS_run e7).1
    have m7 : s7.soft = s5.soft := by rw [(liftS_run e7).2, (liftS_run e6).2]
    have A : OSt goal s.g s8.g s.soft s8.soft ∧ OJ goal s.g s8.g nA.th ∧ OLz goal s.g s8.g nA.laz s8.soft ∧
        OLz goal s.g s8.g nF2.laz s8.soft := by
      split at e8
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e8)
        rw [m7]
        exact ⟨O7, J7, oLz_ofSure _, L7⟩
      · obtain ⟨u, t1, f1, e8⟩ := sbind_some e8
        obtain ⟨g1, m1⟩ := softNew_eq f1
        have hB : NewAt t1.g s5.soft prol t1.soft :=
          ⟨hf7, Or.inr ⟨_, by rw [m1, m7], rfl, (fun k => by cases k), (fun _ => ⟨_, _, by rw [g1]; exact hk7, rfl, rfl⟩),
            (fun a body' ha => by
              cases ha
              refine ⟨by omega, fun x hx => ?_⟩
              rcases G7 x hx with hx | hx
              · have := pre.soft.pl hx; omega
              · omega)⟩⟩
        obtain ⟨O8, J8, L8, G8, b8⟩ := o_softBond (by rw [g1]; exact O7) (by rw [g1]; exact J7.1) (by omega) hB e8
        refine ⟨O8, J8, L8, fun y hy => ⟨(L7 y hy).1, by have := (L7 y hy).2.1; rw [g1] at b8; omega, (L7 y hy).2.2.1, fun hp =>
          (G8 y hp).elim (L7 y hy).2.2.2 fun c => absurd (hl7 y hy) (Nat.not_lt.mpr c)⟩⟩
    obtain ⟨O8, J8, L8, L7'⟩ := A
    obtain ⟨P9, F9, G9⟩ := O8.sub h (hp.at e9 rfl) ⟨J8, L8⟩
    rw [(liftS_run e).2]
    exact post_copyL P9.st P9.j P9.lz (L7'.grow G9 F9.bo) (liftS_run e).1

/-! ## The run with soft calls meets its post -/

/-- **`RunOK` of `runLCS2`**, by induction on the `Nomm`: every case meets `OPost`. -/
theorem runOK_runLCS2 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm) (sup : Option Nomm), RunOK (fun s : GenSf Map => s.g) (fun s => s.soft) (runLCS2 (S := S) env snd sup nm) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup goal region s nex s' e h pre
    rw [runLCS2_eq_consG] at e
    exact (post_consG liftOK_liftS (ihp sup) (ihq sup) h pre e).post
  | n0 ax =>
    intro sup goal region s nex s' e h pre
    have e' : liftS (runLC env sup (Nomm.n0 ax) goal region) s = some (nex, s') := e
    show RunPost goal s.g s'.g nex s.soft s'.soft
    rw [(liftS_run e').2]
    exact (post_runLC0 h pre (liftS_run e').1).post
  | n1 k =>
    intro sup goal region s nex s' e h pre
    cases goal with
    | next laz th => exact (post_medeLS h pre e).post
    | pick z o =>
      have e' : liftS (runLC env sup (Nomm.n1 k) (CGoalL.pick z o) region) s = some (nex, s') := e
      show RunPost _ s.g s'.g nex s.soft s'.soft
      rw [(liftS_run e').2]
      exact (post_runLC1 h pre (liftS_run e').1).post
    | done =>
      have e' : liftS (runLC env sup (Nomm.n1 k) (CGoalL.done : CGoalL S) region) s = some (nex, s') := e
      show RunPost _ s.g s'.g nex s.soft s'.soft
      rw [(liftS_run e').2]
      exact (post_runLC1 h pre (liftS_run e').1).post
  | n2 p q info ihp ihq =>
    intro sup goal region s nex s' e h pre
    exact (post_callLS (ihp sup) (ihq sup) h pre e).post
  | n3 p ih =>
    intro sup goal region s nex s' e h pre
    rw [runLCS2_eq_n3G] at e
    exact (post_n3G liftOK_liftS colOK_S (ih sup) h pre e).post
  | n4 p ih =>
    intro sup goal region s nex s' e h pre
    rw [runLCS2_eq_n4G] at e
    exact (post_n4G liftOK_liftS colOK_S (ih sup) h pre e).post
  | n5 p q ihp ihq =>
    intro sup goal region s nex s' e h pre
    rw [runLCS2_eq_n5G] at e
    exact (post_n5G liftOK_liftS colOK_S (ihp sup) (ihq sup) h pre e).post
  | n6 p q r ihp ihq ihr =>
    intro sup goal region s nex s' e h pre
    cases goal with
    | next laz th => exact (post_sixNextLCS (ihp sup) (ihq sup) (ihr sup) 3 laz th region h pre e).post
    | pick z o =>
      rw [runLCS2_eq_n6G _ _ _ _ _ _ _ _ (fun _ _ h => by cases h)] at e
      exact (post_n6G liftOK_liftS finOK_S (ihp sup) (ihq sup) (ihr sup) h pre e).post
    | done =>
      rw [runLCS2_eq_n6G _ _ _ _ _ _ _ _ (fun _ _ h => by cases h)] at e
      exact (post_n6G liftOK_liftS finOK_S (ihp sup) (ihq sup) (ihr sup) h pre e).post
  | n7 p q ihp ihq =>
    intro sup goal region s nex s' e h pre
    have e' : (runLCS2 env snd (some p) q goal region >>= fun nex => runLCS2 env snd sup p nex.goal region) s =
      some (nex, s') := e
    obtain ⟨n1, s1, e1, e2⟩ := sbind_some e'
    exact (post_n7 (ihp sup) (ihq (some p)) h pre e1 e2).post
  | n10 a v q ihv ihq =>
    intro sup goal region s nex s' e h pre
    rw [runLCS2_eq_n10G] at e
    exact (post_n10G liftOK_liftS (ihv sup) (ihq sup) h pre e).post
  | n11s tag q body ih =>
    intro sup goal region s nex s' e h pre
    rw [runLCS2_eq_n11sG] at e
    exact (post_n11sG liftOK_liftS (ih sup) h pre e).post
  | n11d tag hn q body ihh ihq =>
    intro sup goal region s nex s' e h pre
    rw [runLCS2_eq_n11dG] at e
    exact (post_n11dG liftOK_liftS (ihh sup) (ihq sup) h pre e).post
  | n12 p q ihp ihq =>
    intro sup goal region s nex s' e h pre
    rw [runLCS2_eq_n12G] at e
    exact (post_n12G liftOK_liftS kerfOK_S (ihp sup) (ihq sup) h pre e).post
  | mean p b q body k ihp ihq =>
    intro sup goal region s nex s' e h pre
    rw [runLCS2_eq_meanS] at e
    exact (post_meanS (ihp sup) (ihq sup) h pre e).post

#check @post_consG
#check @post_n3G
#check @post_n4G
#check @post_n5G
#check @post_n6G
#check @post_n7
#check @post_n10G
#check @post_n11sG
#check @post_n11dG
#check @post_n12G
#check @post_runLC0
#check @post_runLC1
#check @post_medeLS
#check @post_meanS
#check @runOK_runLCS2
#print axioms runOK_runLCS2


end Raw
end SkaModel
end Formalization
