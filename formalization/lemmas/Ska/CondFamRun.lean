import lemmas.Ska.CondFamWalk
import lemmas.Ska.CondFamMono

/-!
# `RunCondAt` from `CondFam` over the whole run (track U12)

The family `CondFam g0 rid laz0` (`Ska/CondFam.lean`) is closed under the run by the calculus at its ghost law
`condPd` (C9w's `Pd`) and its frame `condFr` (C9x's `Fr`): `kurs_run` on the n-ary side, `kur_runH` on the unary
side, from the stack of the goal alone with no mark.  Its end is `RunCondV` (`CondFam.runCondV`), so `RunCondAt`
holds at both run kinds given the step facts.

Track U15: the n-ary side runs at C11's switches, the collapse mark `Ac = some condPd` (`+collapse-lazy-atom`'s atom
register on the top's ghost until `+forl` or `inc` defines it) and `Nr = true` (`same` / `sameS` admit no `cond`
writer, `brn` is asked at `%pick` only).  There the step facts are ONE premise, `CondStepOpen Rk g0 rid laz0`, the
fields of `KUStepsGS` that are not proved: `same`, `sameS` (`kuStepsIS_condFam`), `brn` (`condFam_brn`), `hop`
(`condFam_hop`), `simpleNext` (`condFam_simpleNext`), `forl` at the mark (`condFam_forl`), the stack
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

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] [MapKeys Map]

/-- **The step facts of `CondFam` not proved** (track U12; restated by track U15 at C11's switches `Ac = some condPd`,
`Nr = true`): the fields of `KUStepsGS` at `CondFam g0 rid laz0`, the mark `condPd`, the `%6` branches of the run kind
`Rk` (`Hr = True`), but those `CondStepOpen.steps` proves; and the unary run's call blocks (`mono`).  The clause is
EXECUTED after every step at every region head with the atom register pending (U13's mask F).  As quantified, each
field holds or is argued to, but three (section 7 of `track-U15.md`): `tail` and `inc` drop the old top goal's tree
(FALSE at a `%next` goal whose tree holds the only reason of an entry, U14 7.3: the true form asks the dropped tree's
registers defined), `kerf` at a soft lazy block (FALSE: `+soft-ask` in place of `+kern`, U14 3).  Every field also
keeps the side clauses `rg` / `jf` (the jump part of `DI`, which `DI`'s field lemmas prove from `DI`).

Track CU3: ten fields proved and removed (`Ska/CondFamWalk.lean`): `split`, `into`, `copy`, `copyAll`, `pastIf`,
`lazyBound`, `past`, `forkSure`, `meanBond`, `softBond` (the last at the calculus' narrowed field: a sure goal).
ELEVEN are left: `tail`, `leaf`, `fork`, `hopJoin`, `inc`, `collapse`, `lazyShut`, `kerf`, `mede`, `sect`, `mono`.
Found on the way (none proved): `hopJoin` drops `G`'s tree too (true only at a goal with no register, as its call
site has it); `lazyShut` is FALSE as quantified where `s.g.bo = g0.bo` (`+kern`'s proxies are defined at the
goal's target, an old label then); `kerf`, `lazyShut`, `mede`, `collapse` at a soft block move tree registers
into a soft call's `req`, where no reason of `CondWhy` reaches them (a soft reason is missing); the orphan is born
at a tree drop only under a global count the fields do not carry (they run at `noD`).

Track CU4: `hopJoin` proved and removed (`condFam_hopJoin`, at the calculus' narrowed field: a goal with no
register); TEN are left: `tail`, `leaf`, `fork`, `inc`, `collapse`, `lazyShut`, `kerf`, `mede`, `sect`, `mono`.  The
family no longer reads the ghost marks (`CondWhy` has no pending reason: `hopJoin` and `sect` drop the marks of the two
branch elements, so no family that reads them passes these steps as quantified).  The fields below still stand at the
switches `Pd = Ac = some condPd`, whose marks are inert now.  As quantified at the restated family: `collapse` is FALSE
where the atom register is an old root of the goal's tree at an old target (its proxies' entries read it before
`+forl` defines it), and `fork` where its test register is not fresh; EXECUTED (track CU4,
`scratch-2026-12-09/track-cu4/t3.log`): the clause holds after every step when `+collapse-lazy-atom` and the step that
defines its atom (`+forl`, `%4`'s block) are ONE step and `re` and `+fork` are one (the switch `Fk`).  So the next
calculus step is that composite (`track-cu4/NEXT.md`, CALC-COL), with `tail` asked at a block that defines the
dropped goal's registers.

Track CU5: the bundle is at the calculus' switch `Cs = true` (CALC-COL) and at no collapse mark (`Ac = none`): the
fields `collapse` and `inc` are gone, the composites `colForl` and `colInc` (the collapse that answered a register with
the step that defines it, from the family at the collapse's start) stand in their place, OPEN; `forl` no longer reads
`tail`.  `tail` is PROVED and gone: the calculus asks it, at `Cs = true`, only at a block that defines every register
of the dropped goal's tree (`KUBinI`'s switch `Tn`; each site of `%next` proves it: the block's op defines the goal's
register, or the collapse answered no register and the tree has none), and the family keeps such a step
(`condFam_tail`: a `cond` entry that the dropped goal's register defined is defined at the new block).  The bundle is
also at the switch `Fk = true` (`re` and `+fork` one step; `kur_runHAdd` and the unary bundles are generic in `Fk`
now): `fork` is asked from the family before `re`, with the tree's registers distinct and below `re`.  NINE were
left: `leaf`, `fork`, `colForl`, `colInc`, `lazyShut`, `kerf`, `mede`, `sect`, `mono`.  Track CU7: `mono` (the unary
run's call blocks, `MonoKeep`) is PROVED and gone (`monoKeep_condFam`, `Ska/CondFamMono.lean`): the unary run counts
at `keyDK` (`condFam_runKH`), `MonoKeep` is asked at every measure above that floor (its parameter `Ml`), so the
keys of `cond` are below `re` where `+kerf` walks (`condFam_kerfU`, the soft map empty).  EIGHT are left: `leaf`,
`fork`, `colForl`, `colInc`, `lazyShut`, `kerf`, `mede`, `sect`. -/
structure CondStepOpen (Rk : SixRunK S Map) (g0 : Comp.Gen Map) (rid : Nat) (laz0 : Lazy S) : Prop where
  leaf : ∀ (env : CallEnv) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat) (R : List (Lazy S))
    (γ : List Nat) (Gs : List (GEl S (List Nat))),
    ((∃ ax, nm = Nomm.n0 ax) ∨ ∃ k, nm = Nomm.n1 k ∧ ∀ laz th, goal ≠ CGoalL.next laz th) → GoalJ NoA goal →
    KeepI GenSf.g (CondFam g0 rid laz0 ((goal, R, γ) :: Gs)) (fun s => LG goal s.g) (sarG goal)
      (liftS (runLC env sup nm goal region)) noD (fun _ => []) (fun x => CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs))
  /-- Track CU5 (the switch `Fk = true`, CALC-ENT): `re` (the test register `rc`, fresh) and `+fork` as ONE step,
  from the family before `re`, with the goal tree's registers distinct and below `re`.  OPEN (alone, at an old `rc`,
  it is FALSE): needs the path lemma of `+fork`'s loop (`+insert-hop` moves an old lazy block's body to a new label). -/
  fork : ∀ (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat)))
    (s0 s : GenSf Map) (x : NextL S × NextL S) (s' : GenSf Map), CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs) s0 →
    liftS (re : CM Map Nat) s0 = some (rc, s) → LL nex.laz s.g → liftS (forkL nex rc) s = some (x, s') →
    GXl s.g.re (sarR nex.laz) →
    CondFam g0 rid laz0 ((x.1.goal, [], γ) :: (x.2.goal, [], γ) ::
      (CGoalL.next (ofSure Sure.bunt) nex.th, R, pdG (some condPd) γ rc) :: Gs) s'
  /-- Track CU5 (CALC-COL, the switch `Cs = true`): `+collapse-lazy-atom` that answered a register and `+forl` with
  the test block (`%3`, `%5`) as ONE step, from the family at the collapse's start (in place of `collapse` and of
  `forl`'s use of `tail`, both FALSE as quantified alone).  OPEN: as quantified its proof needs the dropped tree
  registers to be orphans (linearity) and a reason for the registers `+soft-ask` moves into a `req`. -/
  colForl : ColForlAt GenSf.g (fun m => liftS m) (CondFam g0 rid laz0) (collapseLazyAtomLS (Map := Map)) true
    Option.none noD (softX fun _ => [])
  /-- Track CU5 (CALC-COL): the same with `%4`'s increment block (in place of `collapse` and `inc`).  OPEN, as
  `colForl`. -/
  colInc : ColIncAt GenSf.g (fun m => liftS m) (CondFam g0 rid laz0) (collapseLazyAtomLS (Map := Map)) true
    Option.none noD (softX fun _ => [])
  lazyShut : ∀ (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))),
    KeepI GenSf.g (CondFam g0 rid laz0 ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs))
      (fun s => LL laz s.g ∧ o + 1 = s.g.bo) (sarR laz) (lazyShutS (Map := Map) o laz) noD (softX fun _ => [])
      (fun l => CondFam g0 rid laz0 ((CGoalL.next l0 (jmp0 o), l :: R, γ) :: Gs))
  /-- `+kerf` (FALSE as quantified at a soft lazy block, U14 3). -/
  kerf : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))), NoA nex.th →
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz)
      (kerfS (Map := Map) nex) noD (softX fun _ => [])
      (fun x => CondFam g0 rid laz0 ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs))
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
      (fun s => True → SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk
        (some (SectB (CondFam g0 rid laz0) l0 l1 th0 th1 nex1 γ0 γ1 th R γ Gs))) []
      (liftS (sect nex0 nex1 th0.there th1.there rb cb cw)) noD (fun _ => [])
      (fun t => CondFam g0 rid laz0 ((CGoalL.pick (jmp0 t.2.1) (jmp0 t.2.2), t.1 :: R, γ) :: Gs))

/-- **`CondFam`'s bundle at C11's switches** (track U12; track U15: at `Ac = some condPd`, `Nr = true`):
`CondStepOpen`'s fields, and the proved ones: `same` / `sameS` (`kuStepsIS_condFam`), `brn` at `%pick`
(`condFam_brn`), `hop` (`condFam_hop`), `simpleNext` (`condFam_simpleNext`), `forl` at the mark (`condFam_forl`),
`pastFork` (`condFam_pastFork`, track CU2), track CU3's ten (`condFam_split`, `condFam_into`, `condFam_copy`,
`condFam_copyAll`, `condFam_pastIf`, `condFam_lazyBound`, `condFam_past`, `condFam_forkSure`, `condFam_meanBond`,
`condFam_softBond`), track CU4's `hopJoin` (`condFam_hopJoin`), the stack
laws (`condFam_leap`, `condFam_drop`), `rst` / `ckAny` at `Ck = True`.  Track CU2: also at C16's switch `Ns = true`
(`same` asks the run's own six neutral steps): with the orphan reason of `CondWhy` the class `NCR` and `KC` is not
enough (a step of it may put a defining op in front of an old block). -/
theorem CondStepOpen.steps {Rk : SixRunK S Map} {g0 : Comp.Gen Map} {rid : Nat} {laz0 : Lazy S}
    (h : CondStepOpen Rk g0 rid laz0) :
    KUStepsGS S Map (CondFam g0 rid laz0) (fun _ => []) (fun _ _ _ => True) True Rk false true (some condPd)
      (Nr := true) (Ns := true) (Fk := true) (Cs := true) where
  toKUBinI := ⟨condFam_past, condFam_copy,
    fun b sur rs G R γ Gs ri hb hj hd => condFam_tail b sur rs G R γ Gs ri hb hj (hd rfl)⟩
  same Gs := (kuStepsIS_condFam (Nw := false) Gs).toKUStepsI
  forl _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  colForl := h.colForl
  colInc := h.colInc
  split := condFam_split
  into := condFam_into
  simpleNext goal R γ Gs hg := condFam_simpleNext goal R γ Gs hg
  pastIf := condFam_pastIf
  lazyBound := condFam_lazyBound
  copyAll := condFam_copyAll
  leaf := h.leaf
  hop b laz th R γ Gs hb hj hf := condFam_hop b laz th R γ Gs hb hj hf
  fork := h.fork
  forkSure := condFam_forkSure
  hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs h1 h2 h3 h4 h5 h6 hG _ _ _ s y s1 n s' e0 e _ i :=
    condFam_hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs h1 h2 h3 h4 h5 h6 (hG rfl) s y s1 n s' e0 e i
  pastFork cod laz nom G R γ Gs := condFam_pastFork cod laz nom G R γ Gs
  rst {_ _ γ _} _ i := ⟨γ, i, trivial⟩
  ckAny _ _ γ := ⟨γ, trivial⟩
  sameS := kuStepsIS_condFam
  collapse _ _ _ _ := trivial
  lazyShut := h.lazyShut
  kerf := h.kerf
  softBond := condFam_softBond
  meanBond := condFam_meanBond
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
    (hx : GXl s.g.re (sarR laz)) (hg : RG s.g) (hf : JFit s.g th) :
    RunCondV s.g s'.g laz rid nex (some (reqPot s'.soft)) :=
  CondFam.runCondV ((kurs_run (dFam_blind fun _ _ => rfl) (fun _ => dAx_noD) (fun _ => kuSteps)
    (fun _ => kuStepsS dAx_noD) (gFam_condFam s.g rid laz) (h s.g rid laz).steps env snd (fun _ => false) q sup [] []
    [] (CGoalL.next laz th) rb (goalJ_next hth) s nex s' hl e).2.2.2.2
    (condFam_start rfl (fun e he => hl.2 e he) hg fun e he j hj => by
      rw [List.mem_singleton] at he; subst he
      simp only [goalJmps, List.mem_singleton] at hj; subst hj; exact hf) (gxd_of_gxl hx))

/-- **`RunCondV` of a unary run** (track U12): `kur_runH` likewise, with the call blocks' `MonoKeep`.  Track CU1: at
C11's switches (`kur_runHAdd`, C16), from `CondStepOpen runKH` as the n-ary side.  Track CU7: from the start potential
of `RunCondAt`; the run counts at `keyDK` (`dFam_keyDK`, as `di_luFin`), so `MonoKeep` is asked above that floor,
where it is a theorem (`monoKeep_condFam`). -/
theorem condFam_runKH (h : ∀ g0 rid laz0, CondStepOpen (S := S) (Map := Map) runKH g0 rid laz0)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (q : Nomm) (laz : Lazy S) (th : Jmp)
    (rb : List Nat) (rid : Nat) (s s' : GenSf Map) (nex : NextL S)
    (e : runKH env snd sup q (CGoalL.next laz th) rb s = some (nex, s')) (hth : NoA th) (hl : LL laz s.g)
    (hx : GXD (keyDK fun _ => false) s.g (reqPot s.soft ++ sarR laz)) (hg : RG s.g) (hf : JFit s.g th) :
    RunCondV s.g s'.g laz rid nex (some (reqPot s'.soft)) := by
  obtain ⟨e1, hsf⟩ := liftS_run e
  refine RunCondV.rq (X := reqPot (GenSf.ofGen s'.g).soft) ?_ fun y hy hge => by
    rw [hsf] at hy; exact absurd ((gxl_of_gxd hx).2 y (List.mem_append_left _ hy)) (Nat.not_lt.mpr hge)
  exact CondFam.runCondV (s' := GenSf.ofGen s'.g) ((kur_runHAdd (gFam_condFam s.g rid laz) (h s.g rid laz).steps
    monoKeep_condFam dFam_keyDK (fun K => dAx_keyDK K) (fun K => kuSteps_keyDK K)
    (fun K => kuStepsS (dAx_keyDK K)) (noRing env) (fun _ => rfl) snd (fun _ => false) q sup [] [] [] [] trivial
    (CGoalL.next laz th) rb (goalJ_next hth) s.g nex s'.g hl e1).2.2.2.2
    (condFam_start rfl (fun e he => hl.2 e he) hg fun e he j hj => by
      rw [List.mem_singleton] at he; subst he
      simp only [goalJmps, List.mem_singleton] at hj; subst hj; exact hf)
    (fun y => by have := gxd_right hx y; simpa [addD, sarG] using this))

/-- **`RunCondAt` on the n-ary side** (track U12): a theorem under `CondStepOpen` (track U15: at C11's switches; its
start's `RG` and `RunPre`'s jump fit are `RunCondAt`'s own premises). -/
theorem runCondAt_runLCS2 (h : ∀ g0 rid laz0, CondStepOpen (S := S) (Map := Map) runLCS2 g0 rid laz0) :
    RunCondAt (S := S) (Map := Map) runLCS2 :=
  fun env snd sup q laz th rb rid s s' nex _ e hg pre hl hx =>
    condFam_runLCS2 h env snd sup q laz th rb rid s s' nex e (pre.args laz th rfl) hl (gxl_of_gxd (gxd_right hx)) hg
      pre.fit.1

/-- **`RunCondAt` on the unary side** (track U12; track CU1: under `CondStepOpen runKH`, as the n-ary side). -/
theorem runCondAt_runKH (h : ∀ g0 rid laz0, CondStepOpen (S := S) (Map := Map) runKH g0 rid laz0) :
    RunCondAt (S := S) (Map := Map) runKH :=
  fun env snd sup q laz th rb rid s s' nex _ e hg pre hl hx =>
    condFam_runKH h env snd sup q laz th rb rid s s' nex e (pre.args laz th rfl) hl hx hg pre.fit.1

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
