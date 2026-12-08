import lemmas.Ska.CondFamStep

/-!
# `RunCondAt` from `CondFam` over the whole run (track U12)

The family `CondFam g0 rid laz0` (`Ska/CondFam.lean`) is closed under the run by the calculus at its ghost law
`condPd` (C9w's `Pd`) and its frame `condFr` (C9x's `Fr`): `kurs_run` on the n-ary side, `kur_runH` on the unary
side, from the stack of the goal alone with no mark.  Its end is `RunCondV` (`CondFam.runCondV`), so `RunCondAt`
holds at both run kinds given the step facts.

Track U15: the n-ary side runs at C11's switches, the collapse mark `Ac = some condPd` (`+collapse-lazy-atom`'s atom
register on the top's ghost until `+forl` or `inc` defines it) and `Nr = true` (`same` / `sameS` admit no `cond`
writer, `brn` is asked at `%pick` only).  There the step facts are ONE premise, `CondStepOpen Rk g0 rid laz0`, the
fields of `KUStepsGS` that are not proved: `same`, `sameS` (`kuStepsIS_condFam`), `brn` (`condFam_brn`), the stack
laws `leap`, `drop` (`condFam_leap`, `condFam_drop`), `rst`, `ckAny` (at `Ck = True`) and the fields that are `True`
at these switches are proved (`CondStepOpen.steps`).  The clause the premise keeps, with the atom register pending,
is EXECUTED after EVERY step at every head (U13's mask F, `checks/Ska/SectCondFamStep.lean`).  The unary side
(`kur_runH`) is not lifted to C11's switches yet (track C16): `runCondAt_runKH` asks the whole bundle at the
defaults, FALSE as quantified (U13: `collapse`; U14: `brn` at `%next`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The step facts of `CondFam` not proved** (track U12; restated by track U15 at C11's switches `Ac = some condPd`,
`Nr = true`): the fields of `KUStepsGS` at `CondFam g0 rid laz0`, the mark `condPd`, the `%6` branches of the run kind
`Rk` (`Hr = True`), but those `CondStepOpen.steps` proves; and the unary run's call blocks (`mono`).  The clause is
EXECUTED after every step at every region head with the atom register pending (U13's mask F).  As quantified, each
field holds or is argued to, but three (section 7 of `track-U15.md`): `tail` and `inc` drop the old top goal's tree
(FALSE at a `%next` goal whose tree holds the only reason of an entry, U14 7.3: the true form asks the dropped tree's
registers defined), `kerf` at a soft lazy block (FALSE: `+soft-ask` in place of `+kern`, U14 3).  Every field also
keeps the side clauses `rg` / `jf` (the jump part of `DI`, which `DI`'s field lemmas prove from `DI`). -/
structure CondStepOpen (Rk : SixRunK S Map) (g0 : Comp.Gen Map) (rid : Nat) (laz0 : Lazy S) : Prop
    extends KUBinI S Map GenSf.g (fun m => liftS m) (CondFam g0 rid laz0) NoA true false Option.none where
  forl : ∀ (r o : Nat) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))),
    NoA th →
    KeepI GenSf.g (CondFam g0 rid laz0 ((CGoalL.next laz th, R, acG (some condPd) γ (some (r, o))) :: Gs))
      (fun s => ForlAt o th s.g) [r] (liftS (Comp.forl r o : CM Map (Nat × Nat))) noD (fun _ => [])
      (fun _ => CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs))
  split : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))), NoA nex.th →
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz)
      (liftS (splitL nex)) noD (fun _ => [])
      (fun x => CondFam g0 rid laz0 ((CGoalL.next x.1 (jmp0 x.2.2), x.2.1 :: R, γ) :: Gs))
  into : ∀ (nex : NextL S) (axe : Nat) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))), NoA nex.th →
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz)
      (liftS (intoL nex axe)) noD (fun _ => [])
      (fun x => CondFam g0 rid laz0 ((CGoalL.next x.2.1 (jmp0 x.2.2), x.1 :: R, γ) :: Gs))
  simpleNext : ∀ (goal : CGoalL S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))), GoalJ NoA goal →
    KeepI GenSf.g (CondFam g0 rid laz0 ((goal, R, γ) :: Gs)) (fun s => LG goal s.g) (sarG goal)
      (liftS (simpleNextL goal)) noD (fun _ => []) (fun x => CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs))
  pastIf : ∀ (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) (R : List (Lazy S))
    (γ : List Nat) (Gs : List (GEl S (List Nat))), NoA nex.th →
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz)
      (liftS (pastIfL snd nex nom region)) noD (fun _ => []) (fun x => CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs))
  lazyBound : ∀ (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))),
    NoA nex.th →
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz)
      (liftS (lazyBound nex region)) noD (fun _ => []) (fun x => CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs))
  copyAll : ∀ (nex : NextL S) (bys : List (Lazy S)) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))),
    NoA nex.th →
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, bys ++ R, γ) :: Gs)) (fun s => LG nex.goal s.g ∧ ∀ b ∈ bys, LL b s.g)
      (sarR nex.laz ++ bys.flatMap sarR) (liftS (copyAll nex bys)) noD (fun _ => [])
      (fun x => CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs))
  leaf : ∀ (env : CallEnv) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat) (R : List (Lazy S))
    (γ : List Nat) (Gs : List (GEl S (List Nat))),
    ((∃ ax, nm = Nomm.n0 ax) ∨ ∃ k, nm = Nomm.n1 k ∧ ∀ laz th, goal ≠ CGoalL.next laz th) → GoalJ NoA goal →
    KeepI GenSf.g (CondFam g0 rid laz0 ((goal, R, γ) :: Gs)) (fun s => LG goal s.g) (sarG goal)
      (liftS (runLC env sup nm goal region)) noD (fun _ => []) (fun x => CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs))
  hop : ∀ (b : Blob) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))),
    BlobOk true b Option.none Option.none → (∀ j ∈ getJmps b.fin, NoA j) → b.fin = Termin.hop th →
    KeepI GenSf.g (CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs)) (fun _ => True) [] (liftS (emit b : CM Map Nat))
      noD (fun _ => []) (fun o => CondFam g0 rid laz0 ((CGoalL.next laz (jmp0 o), R, γ) :: Gs))
  fork : ∀ (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))),
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz)
      (liftS (forkL nex rc)) noD (fun _ => [])
      (fun x => CondFam g0 rid laz0 ((x.1.goal, [], γ) :: (x.2.goal, [], γ) ::
        (CGoalL.next (ofSure Sure.bunt) nex.th, R, pdG (some condPd) γ rc) :: Gs))
  forkSure : ∀ (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))), NoA th →
    noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true →
    KeepI GenSf.g (CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs)) (fun _ => True) (flattenNeed laz.sure.ned)
      (forkSureO (fun m => liftS m) laz.sure th.there) noD (fun _ => [])
      (fun x => CondFam g0 rid laz0 ((CGoalL.next (ofSure x.2.1) (jmp0 x.1.1), [], γ) ::
        (CGoalL.next (ofSure x.2.2) (jmp0 x.1.2), [], γ) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs))
  hopJoin : ∀ (b0 b : Blob) (l0 l1 : Lazy S) (th0 th1 : Jmp) (G : CGoalL S) (γ0 γ1 : List Nat) (R : List (Lazy S))
    (γ : List Nat) (Gs : List (GEl S (List Nat))), BlobOk true b0 Option.none Option.none →
    (∀ j ∈ getJmps b0.fin, NoA j) → b0.fin = Termin.hop th0 → BlobOk true b Option.none Option.none →
    (∀ j ∈ getJmps b.fin, NoA j) → b.fin = Termin.hop th1 → ∀ (s : GenSf Map) y s1 n s',
    liftS (emit b0 : CM Map Nat) s = some (y, s1) → liftS (emit b : CM Map Nat) s1 = some (n, s') →
    CondFam g0 rid laz0 ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) s →
    CondFam g0 rid laz0 ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs) s'
  pastFork : ∀ (cod : Bell → Option Bool) (laz : Lazy S) (nom : Nomm) (G : CGoalL S) (R : List (Lazy S)) (γ : List Nat)
    (Gs : List (GEl S (List Nat))),
    KeepI GenSf.g (CondFam g0 rid laz0 ((G, laz :: R, γ) :: Gs)) (fun _ => True) []
      (liftS (liftO (pastFork cod laz nom) : CM Map (Lazy S))) noD (fun _ => [])
      (fun l => CondFam g0 rid laz0 ((G, l :: R, γ) :: Gs))
  /-- `%4`'s increment block from the collapse mark (C11's `inc`): as `tail`, it drops `G`'s tree (FALSE as
  quantified, U14 7.3). -/
  inc : ∀ (arg pro o : Nat) (G : CGoalL S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat)))
    (ri : List Nat), BlobOk true ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ Option.none Option.none →
    KeepI GenSf.g (CondFam g0 rid laz0 ((G, R, acG (some condPd) γ (some (pro, o))) :: Gs))
      (fun s => TailJ G ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ s.g ∧
        TailR (fun _ => (lazyReg arg : Sure S)) (fun _ => []) ri s.g) ri
      (liftS (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ : CM Map Nat)) noD (fun _ => [])
      (fun o' => CondFam g0 rid laz0 ((CGoalL.next (ofSure (lazyReg arg)) (jmp0 o'), R, γ) :: Gs))
  /-- `+collapse-lazy-atom`, its atom register on the top's ghost (C11's mark `Ac`; U13: FALSE without it). -/
  collapse : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))),
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz)
      (collapseLazyAtomLS (Map := Map) nex) noD (softX fun _ => [])
      (fun x => CondFam g0 rid laz0 ((nex.goal, R, acG (some condPd) γ x) :: Gs))
  lazyShut : ∀ (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))),
    KeepI GenSf.g (CondFam g0 rid laz0 ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs))
      (fun s => LL laz s.g ∧ o + 1 = s.g.bo) (sarR laz) (lazyShutS (Map := Map) o laz) noD (softX fun _ => [])
      (fun l => CondFam g0 rid laz0 ((CGoalL.next l0 (jmp0 o), l :: R, γ) :: Gs))
  /-- `+kerf` (FALSE as quantified at a soft lazy block, U14 3). -/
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
  mono : MonoKeep (S := S) (fun Gs (g : Comp.Gen Map) => CondFam g0 rid laz0 Gs (GenSf.ofGen g))

/-- **`CondFam`'s bundle at C11's switches** (track U12; track U15: at `Ac = some condPd`, `Nr = true`):
`CondStepOpen`'s fields, and the proved ones: `same` / `sameS` (`kuStepsIS_condFam`), `brn` at `%pick`
(`condFam_brn`), the stack laws (`condFam_leap`, `condFam_drop`), `rst` / `ckAny` at `Ck = True`. -/
theorem CondStepOpen.steps {Rk : SixRunK S Map} {g0 : Comp.Gen Map} {rid : Nat} {laz0 : Lazy S}
    (h : CondStepOpen Rk g0 rid laz0) :
    KUStepsGS S Map (CondFam g0 rid laz0) (fun _ => []) (fun _ _ _ => True) True Rk false true (some condPd)
      (Ac := some condPd) (Nr := true) where
  toKUBinI := h.toKUBinI
  same Gs := (kuStepsIS_condFam (Nw := false) Gs).toKUStepsI
  forl := h.forl
  split := h.split
  into := h.into
  simpleNext := h.simpleNext
  pastIf := h.pastIf
  lazyBound := h.lazyBound
  copyAll := h.copyAll
  leaf := h.leaf
  hop := h.hop
  fork := h.fork
  forkSure := h.forkSure
  hopJoin := h.hopJoin
  pastFork := h.pastFork
  rst {_ _ γ _} _ i := ⟨γ, i, trivial⟩
  ckAny _ _ γ := ⟨γ, trivial⟩
  inc := h.inc
  sameS := kuStepsIS_condFam
  collapse := h.collapse
  lazyShut := h.lazyShut
  kerf := h.kerf
  softBond := h.softBond
  meanBond := h.meanBond
  mede := h.mede
  sect := h.sect
  leap _ _ _ _ _ _ _ _ _ _ hl i := condFam_leap hl i
  drop _ _ _ _ _ _ hn i := condFam_drop hn i
  brn b rc y n R γ Gs hb hj := condFam_brn rfl b rc R γ Gs (fun _ p => p.1) hb hj

/-- **`RunCondV` of an n-ary run** (track U12; track U15: at C11's switches, from `RG` and the goal's jump fit at the
start): `kurs_run` at `CondFam s.g rid laz` from the stack of the goal alone with no mark (`condFam_start`), its end by
`CondFam.runCondV`. -/
theorem condFam_runLCS2 (h : ∀ g0 rid laz0, CondStepOpen (S := S) (Map := Map) runLCS2 g0 rid laz0)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (q : Nomm) (laz : Lazy S) (th : Jmp)
    (rb : List Nat) (rid : Nat) (s s' : GenSf Map) (nex : NextL S)
    (e : runLCS2 env snd sup q (CGoalL.next laz th) rb s = some (nex, s')) (hth : NoA th) (hl : LL laz s.g)
    (hx : GXl s.g.re (sarR laz)) (hg : RG s.g) (hf : JFit s.g th) : RunCondV s.g s'.g laz rid nex :=
  CondFam.runCondV ((kurs_run (dFam_blind fun _ _ => rfl) (fun _ => dAx_noD) (fun _ => kuSteps)
    (fun _ => kuStepsS dAx_noD) (gFam_condFam s.g rid laz) (h s.g rid laz).steps env snd (fun _ => false) q sup [] []
    [] (CGoalL.next laz th) rb (goalJ_next hth) s nex s' hl e).2.2.2.2
    (condFam_start rfl (fun e he => hl.2 e he) hg fun e he j hj => by
      rw [List.mem_singleton] at he; subst he
      simp only [goalJmps, List.mem_singleton] at hj; subst hj; exact hf) (gxd_of_gxl hx))

/-- **`RunCondV` of a unary run** (track U12): `kur_runH` likewise, with the call blocks' `MonoKeep`.  Track U15:
`kur_runH` is at the defaults (`Ac = none`, `Nr = false`; C16 lifts it), so the premise is the whole bundle there,
FALSE as quantified (U13: `collapse`; U14: `brn` at `%next`, `same` at `+proxy`). -/
theorem condFam_runKH
    (h : ∀ g0 rid laz0, KUStepsGS S Map (CondFam (S := S) (Map := Map) g0 rid laz0) (fun _ => []) (fun _ _ _ => True)
      True runKH false true (some condPd))
    (hm : ∀ g0 rid laz0, MonoKeep (S := S) (fun Gs (g : Comp.Gen Map) => CondFam (Map := Map) g0 rid laz0 Gs (GenSf.ofGen g)))
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (q : Nomm) (laz : Lazy S) (th : Jmp)
    (rb : List Nat) (rid : Nat) (s s' : GenSf Map) (nex : NextL S)
    (e : runKH env snd sup q (CGoalL.next laz th) rb s = some (nex, s')) (hth : NoA th) (hl : LL laz s.g)
    (hx : GXl s.g.re (sarR laz)) (hg : RG s.g) (hf : JFit s.g th) : RunCondV s.g s'.g laz rid nex := by
  obtain ⟨e1, -⟩ := liftS_run e
  exact CondFam.runCondV (s' := GenSf.ofGen s'.g) ((kur_runH (gFam_condFam s.g rid laz) (h s.g rid laz)
    (hm s.g rid laz) (dFam_blind fun _ _ => rfl) (fun _ => dAx_noD) (fun _ => kuSteps)
    (fun _ => kuStepsS dAx_noD) (noRing env) (fun _ => rfl) snd (fun _ => false) q sup [] [] []
    (CGoalL.next laz th) rb (goalJ_next hth) s.g nex s'.g hl e1).2.2.2.2
    (condFam_start rfl (fun e he => hl.2 e he) hg fun e he j hj => by
      rw [List.mem_singleton] at he; subst he
      simp only [goalJmps, List.mem_singleton] at hj; subst hj; exact hf) (gxd_of_gxl hx))

/-- **`RunCondAt` on the n-ary side** (track U12): a theorem under `CondStepOpen` (track U15: at C11's switches; its
start's `RG` and `RunPre`'s jump fit are `RunCondAt`'s own premises). -/
theorem runCondAt_runLCS2 (h : ∀ g0 rid laz0, CondStepOpen (S := S) (Map := Map) runLCS2 g0 rid laz0) :
    RunCondAt (S := S) (Map := Map) runLCS2 :=
  fun env snd sup q laz th rb rid s s' nex _ e hg pre hl hx =>
    condFam_runLCS2 h env snd sup q laz th rb rid s s' nex e (pre.args laz th rfl) hl hx hg pre.fit.1

/-- **`RunCondAt` on the unary side** (track U12): a theorem under the whole bundle at the defaults (track U15: FALSE
as quantified there; C16 lifts `kur_runH` to C11's switches, then `CondStepOpen runKH` takes its place). -/
theorem runCondAt_runKH
    (h : ∀ g0 rid laz0, KUStepsGS S Map (CondFam (S := S) (Map := Map) g0 rid laz0) (fun _ => []) (fun _ _ _ => True)
      True runKH false true (some condPd))
    (hm : ∀ g0 rid laz0, MonoKeep (S := S) (fun Gs (g : Comp.Gen Map) => CondFam (Map := Map) g0 rid laz0 Gs (GenSf.ofGen g))) :
    RunCondAt (S := S) (Map := Map) runKH :=
  fun env snd sup q laz th rb rid s s' nex _ e hg pre hl hx =>
    condFam_runKH h hm env snd sup q laz th rb rid s s' nex e (pre.args laz th rfl) hl hx hg pre.fit.1

#check @CondStepOpen
#check @CondStepOpen.steps
#check @condFam_runLCS2
#check @condFam_runKH
#check @runCondAt_runLCS2
#check @runCondAt_runKH
#print axioms CondStepOpen.steps
#print axioms runCondAt_runLCS2
#print axioms runCondAt_runKH

end Raw
end SkaModel
end Formalization
