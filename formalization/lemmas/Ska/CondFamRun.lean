import lemmas.Ska.CondFam

/-!
# `RunCondAt` from `CondFam` over the whole run (track U12)

The family `CondFam g0 rid laz0` (`Ska/CondFam.lean`) is closed under the run by the calculus at its ghost law
`condPd` (C9w's `Pd`) and its frame `condFr` (C9x's `Fr`): `kurs_run` on the n-ary side, `kur_runH` on the unary
side, from the stack of the goal alone with no mark.  Its end is `RunCondV` (`CondFam.runCondV`), so `RunCondAt`
holds at both run kinds given the step facts.

The step facts are ONE premise, `CondStepOpen Rk g0 rid laz0` (EXECUTED at the start and the end of every sub-run
against every enclosing run, at the region head and at a head no tag holds, `checks/Ska/SectCondFamCheck.lean`; track
U13: after EVERY step, `checks/Ska/SectCondFamStep.lean`: at the region head it holds everywhere, at a head no tag
holds its field `collapse` is FALSE, executed: `+collapse-lazy-atom` puts proxies of its atom register, defined only
by the next block; with that register pending until then (a ghost mark, as `condPd`) the clause holds at every step
at every head):
the fields of `KUStepsGS` at `CondFam g0 rid laz0` (the `KUStepsG` part and the soft and `+sect` / `brn` fields) and
the unary run's call blocks (`MonoKeep`).  What each must show (U11 7.2): a register that leaves the stack's trees
becomes defined at a new label (`+past`, `+copy`, `+split`, `+into`, `+lazy-shut`, `+kerf`, `+mede`, `+collapse`);
a definition survives (the old blocks keep their parameters and ops); no entry of `laz0` comes to reach a new
label; the writers: `forkL`'s proxies (pending, the mark `condPd` on the pending element), `+kern`'s and
`+collapse-lazy-atom`'s (the top's root at its target), `+sect`'s (the join's new parameter), and `brn` (the mark
becomes the test's tree).  The stack laws `leap` and `drop` are proved (`condFam_leap`, `condFam_drop`), and so is
`tailBond` (nothing at `Nw = false`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The step facts of `CondFam`** (track U12; EXECUTED at every sub-run's start and end against every enclosing run,
`famB` of `checks/Ska/SectCondFamCheck.lean`; track U13: FALSE as quantified, its field `collapse` fails after
`+collapse-lazy-atom` at a region head no tag holds, `checks/Ska/SectCondFamStep.lean`): the fields of `KUStepsGS` at `CondFam g0 rid laz0`,
at the mark `condPd`, the `%6` branches of the run kind `Rk` (`Hr = True`), but the stack laws (`leap`, `drop`:
`condFam_leap`, `condFam_drop`) and `tailBond`; and the unary run's call blocks (`mono`).  Track U14 (`Ska/CondFamStep.lean`, at the product with `DI`):
`brn` PROVED at a goal with no tree (`condFam_brn`; FALSE as quantified at a `%next` goal), the neutral steps that
write no `cond` entry PROVED (`condFam_neutral`, `kuStepsIS_condFam`; `same` itself admits `+proxy`, U13). -/
structure CondStepOpen (Rk : SixRunK S Map) (g0 : Comp.Gen Map) (rid : Nat) (laz0 : Lazy S) : Prop
    extends KUStepsG S Map GenSf.g (fun m => liftS m) (CondFam g0 rid laz0) (fun _ _ _ => True) true (some condPd) where
  sameS : ∀ Gs : List (GEl S (List Nat)),
    KUStepsIS S Map (CondFam g0 rid laz0 Gs) (fun _ => []) (fun _ m => NCRh true m) False false
  collapse : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))),
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz)
      (collapseLazyAtomLS (Map := Map) nex) noD (softX fun _ => []) (fun _ => CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs))
  lazyShut : ∀ (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))),
    KeepI GenSf.g (CondFam g0 rid laz0 ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs))
      (fun s => LL laz s.g ∧ o + 1 = s.g.bo) (sarR laz) (lazyShutS (Map := Map) o laz) noD (softX fun _ => [])
      (fun l => CondFam g0 rid laz0 ((CGoalL.next l0 (jmp0 o), l :: R, γ) :: Gs))
  kerf : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))), NoA nex.th →
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz)
      (kerfS (Map := Map) nex) noD (softX fun _ => [])
      (fun x => CondFam g0 rid laz0 ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs))
  softBond : ∀ (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))),
    NoA nex.th →
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs)) (fun _ => NewOk false) (sarR nex.laz)
      (softBond (Map := Map) nex region) noD (softX fun _ => []) (fun x => CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs))
  meanBond : ∀ (prol : Nat) (b : Bell) (subNed : Need) (t : Nat) (aux : Option (Nat × Noun)) (region : List Nat)
    (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))),
    KeepI GenSf.g (CondFam g0 rid laz0 ((CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol), R, γ) :: Gs))
      (fun _ => NewOk false) (sarR (ofSure (⟨subNed, HoonSet.empty⟩ : Sure S)))
      (meanBondS (S := S) (Map := Map) prol b subNed t aux region) noD (softX fun _ => [])
      (fun x => CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs))
  mede : ∀ (th : Jmp) (som : Noun) (laz : Lazy S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))),
    NoA th →
    KeepI GenSf.g (CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs)) (fun _ => True) (sarR laz)
      (medeLS (Map := Map) th som laz) noD (softX fun _ => [])
      (fun o => CondFam g0 rid laz0 ((CGoalL.next (ofSure Sure.bunt) (jmp0 o), R, γ) :: Gs))
  sect : ∀ (laz : Lazy S) (s0 : GenSf Map) (nex0 nex1 : NextL S) (l0 l1 : Lazy S) (th0 th1 : Jmp) (rb : List Nat)
    (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : List Nat) (R : List (Lazy S)) (γ : List Nat)
    (Gs : List (GEl S (List Nat))),
    True → True → PdStart (some condPd) (CondFam g0 rid laz0) (CGoalL.next laz th) R γ Gs s0 →
    KeepI GenSf.g (CondFam g0 rid laz0
        ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs))
      (fun s => True → SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk) []
      (liftS (sect nex0 nex1 th0.there th1.there rb cb cw)) noD (fun _ => [])
      (fun t => CondFam g0 rid laz0 ((CGoalL.pick (jmp0 t.2.1) (jmp0 t.2.2), t.1 :: R, γ) :: Gs))
  brn : ∀ (b : Blob) (rc : Nat) (G : CGoalL S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))),
    BlobOk true b → (∀ j ∈ getJmps b.fin, NoA j) →
    KeepI GenSf.g (CondFam g0 rid laz0 ((G, R, pdG (some condPd) γ rc) :: Gs))
      (fun s => TailJ G b s.g ∧ TailR (fun _ => (⟨Need.this rc, HoonSet.empty⟩ : Sure S)) (fun _ => []) [rc] s.g) [rc]
      (liftS (emit b : CM Map Nat)) noD (fun _ => [])
      (fun o => CondFam g0 rid laz0 ((CGoalL.next (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o), R, γ) :: Gs))
  mono : MonoKeep (S := S) (fun Gs (g : Comp.Gen Map) => CondFam g0 rid laz0 Gs (GenSf.ofGen g))

/-- **`CondFam`'s bundle** (track U12): `CondStepOpen`'s fields, the stack laws proved. -/
theorem CondStepOpen.steps {Rk : SixRunK S Map} {g0 : Comp.Gen Map} {rid : Nat} {laz0 : Lazy S}
    (h : CondStepOpen Rk g0 rid laz0) :
    KUStepsGS S Map (CondFam g0 rid laz0) (fun _ => []) (fun _ _ _ => True) True Rk false true (some condPd) where
  toKUStepsG := h.toKUStepsG
  sameS := h.sameS
  collapse := h.collapse
  lazyShut := h.lazyShut
  kerf := h.kerf
  softBond := h.softBond
  meanBond := h.meanBond
  mede := h.mede
  sect := h.sect
  leap _ _ _ _ _ _ _ _ _ _ hl i := condFam_leap hl i
  drop _ _ _ _ _ _ hn i := condFam_drop hn i
  brn := h.brn

/-- **`RunCondV` of an n-ary run** (track U12): `kurs_run` at `CondFam s.g rid laz` from the stack of the goal alone
with no mark (`condFam_start`), its end by `CondFam.runCondV`. -/
theorem condFam_runLCS2 (h : ∀ g0 rid laz0, CondStepOpen (S := S) (Map := Map) runLCS2 g0 rid laz0)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (q : Nomm) (laz : Lazy S) (th : Jmp)
    (rb : List Nat) (rid : Nat) (s s' : GenSf Map) (nex : NextL S)
    (e : runLCS2 env snd sup q (CGoalL.next laz th) rb s = some (nex, s')) (hth : NoA th) (hl : LL laz s.g)
    (hx : GXl s.g.re (sarR laz)) : RunCondV s.g s'.g laz rid nex :=
  CondFam.runCondV ((kurs_run (dFam_blind fun _ _ => rfl) (fun _ => dAx_noD) (fun _ => kuSteps)
    (fun _ => kuStepsS dAx_noD) (gFam_condFam s.g rid laz) (h s.g rid laz).steps env snd (fun _ => false) q sup [] []
    [] (CGoalL.next laz th) rb (goalJ_next hth) s nex s' hl e).2.2.2.2 (condFam_start rfl fun e he => hl.2 e he) (gxd_of_gxl hx))

/-- **`RunCondV` of a unary run** (track U12): `kur_runH` likewise, with the call blocks' `MonoKeep`. -/
theorem condFam_runKH (h : ∀ g0 rid laz0, CondStepOpen (S := S) (Map := Map) runKH g0 rid laz0)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (q : Nomm) (laz : Lazy S) (th : Jmp)
    (rb : List Nat) (rid : Nat) (s s' : GenSf Map) (nex : NextL S)
    (e : runKH env snd sup q (CGoalL.next laz th) rb s = some (nex, s')) (hth : NoA th) (hl : LL laz s.g)
    (hx : GXl s.g.re (sarR laz)) : RunCondV s.g s'.g laz rid nex := by
  obtain ⟨e1, -⟩ := liftS_run e
  exact CondFam.runCondV (s' := GenSf.ofGen s'.g) ((kur_runH (gFam_condFam s.g rid laz) (h s.g rid laz).steps
    (h s.g rid laz).mono (dFam_blind fun _ _ => rfl) (fun _ => dAx_noD) (fun _ => kuSteps)
    (fun _ => kuStepsS dAx_noD) (noRing env) (fun _ => rfl) snd (fun _ => false) q sup [] [] []
    (CGoalL.next laz th) rb (goalJ_next hth) s.g nex s'.g hl e1).2.2.2.2 (condFam_start rfl fun e he => hl.2 e he) (gxd_of_gxl hx))

/-- **`RunCondAt` on the n-ary side** (track U12): a theorem under `CondStepOpen` (EXECUTED; FALSE at
`collapse` as quantified, track U13). -/
theorem runCondAt_runLCS2 (h : ∀ g0 rid laz0, CondStepOpen (S := S) (Map := Map) runLCS2 g0 rid laz0) :
    RunCondAt (S := S) (Map := Map) runLCS2 :=
  fun env snd sup q laz th rb rid s s' nex _ e _ pre hl hx =>
    condFam_runLCS2 h env snd sup q laz th rb rid s s' nex e (pre.args laz th rfl) hl hx

/-- **`RunCondAt` on the unary side** (track U12): a theorem under `CondStepOpen` (EXECUTED; FALSE at
`collapse` as quantified, track U13). -/
theorem runCondAt_runKH (h : ∀ g0 rid laz0, CondStepOpen (S := S) (Map := Map) runKH g0 rid laz0) :
    RunCondAt (S := S) (Map := Map) runKH :=
  fun env snd sup q laz th rb rid s s' nex _ e _ pre hl hx =>
    condFam_runKH h env snd sup q laz th rb rid s s' nex e (pre.args laz th rfl) hl hx

#check @CondStepOpen
#check @CondStepOpen.steps
#check @condFam_runLCS2
#check @condFam_runKH
#check @runCondAt_runLCS2
#check @runCondAt_runKH
#print axioms runCondAt_runLCS2
#print axioms runCondAt_runKH

end Raw
end SkaModel
end Formalization
