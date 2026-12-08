import lemmas.Ska.CondFamWalk
import lemmas.Ska.CondFamMono
import lemmas.Ska.CondFamFork
import lemmas.Ska.CondFamCol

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
`fork`, `colForl`, `colInc`, `lazyShut`, `kerf`, `mede`, `sect`.

Track CU8 (CALC-MS): the record has a parameter `E`, the state fact of the run that reads it (default `fun _ => True`,
the n-ary run; `fun s => ¬ SoftNE s` at the unary run, whose soft map is empty), and the bundle is at the calculus'
switches `Sm = true`, `Dl = some keyDK`, `Ms = some E`: `kerf`, `lazyShut` (and `sect`) are asked at every measure
under the stack tie above the floor `keyDK`.  A field proved at the empty soft map is asked only where `E s` and
`SoftNE s`, so at the unary run it asks NOTHING: `kerf` (`condFam_kerfE`), `lazyShut` (`condFam_lazyShutE`, with
the history of its label) and `mede` (`condFam_medeE`) are in that form.  Track CU8 (the wiring of CF1's
`condFam_fork`): `fork` too (`condFam_forkE`; the calculus hands the potential of the state before `re` under the
stack tie, the parameter `Ms` of `KUStepsG`).  The `leaf` vertical (`condFam_leaf`; the tree reason of `CondWhy`
carries `g0.re ≤ df`, so the tree `%0 0` drops leaves orphans, `CondFam.dropTree`): `leaf` was asked at the unary
run only at the pure answers of `%1 0` / `%1 1` at a goal `%pick`.  Track CU9: the family has the pick clause
(`CondFam.pk`: both targets of every `%pick` goal of the stack are labels the run made, with a block, that no entry of
the run's goal tree reaches), so those answers keep the family (`CondFam.pickAns`) and `leaf` asks NOTHING at the
unary run.  The composites `colForl` and `colInc` (the calculus hands them the stack tie and the state fact at every
measure, the guard of `ColForlAt` / `ColIncAt`, `MsCol`): asked only where the soft map is NOT empty; at the empty
one they are the theorems `condFam_colForlE` / `condFam_colIncE` (`Ska/CondFamCol.lean`: the collapse's start drops
the tree's root registers to orphans, `CondFam.dropSub`; the walk's ops define the entries' registers and its new
`cond` entries are proxies of the atom register, which the block of `+forl` / `%4` defines at a new label).  ONE
field is still asked at the unary run: `sect`. -/
structure CondStepOpen (Rk : SixRunK S Map) (g0 : Comp.Gen Map) (rid : Nat) (laz0 : Lazy S)
    (E : GenSf Map → Prop := fun _ => True) : Prop where
  /-- Track CU8 (CALC-MS): at every measure under the stack tie, asked only where the soft map is NOT empty
  (elsewhere it is the theorem `condFam_leaf`; track CU9: also at the pure answers of `%1 0` / `%1 1` at a goal
  `%pick`, by the pick clause `CondFam.pk`), so at the unary run it asks NOTHING. -/
  leaf : ∀ (env : CallEnv) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat) (R : List (Lazy S))
    (γ : List Nat) (Gs : List (GEl S (List Nat))),
    ((∃ ax, nm = Nomm.n0 ax) ∨ ∃ k, nm = Nomm.n1 k ∧ ∀ laz th, goal ≠ CGoalL.next laz th) → GoalJ NoA goal →
    ∀ D : Comp.Gen Map → Nat → Nat, TieD (some (keyDK fun _ => false)) true R Gs D →
    KeepI GenSf.g (CondFam g0 rid laz0 ((goal, R, γ) :: Gs))
      (fun s => (E s ∧ SoftNE s) ∧ LG goal s.g) (sarG goal)
      (liftS (runLC env sup nm goal region)) D (fun _ => []) (fun x => CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs))
  /-- Track CU5 (the switch `Fk = true`, CALC-ENT): `re` (the test register `rc`, fresh) and `+fork` as ONE step,
  from the family before `re`, with the goal tree's registers distinct and below `re`.  Track CU8 (CALC-MS; CF1
  proved the path lemma of `+fork`'s loop, `condFam_fork`): asked only where the soft map is NOT empty (at the empty
  one it is the theorem `condFam_forkE`), at every measure under the stack tie, with the potential of the goal's tree
  at the state before `re`.  What is missing there: the test register is in no req need of the soft map
  (`condFam_fork`'s `hnq`; the run's potential here is at `Rq = fun _ => []`). -/
  fork : ∀ (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat)))
    (D : Comp.Gen Map → Nat → Nat), TieD (some (keyDK fun _ => false)) true R Gs D →
    ∀ (s0 s : GenSf Map) (x : NextL S × NextL S) (s' : GenSf Map), CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs) s0 →
    E s0 ∧ SoftNE s0 → liftS (re : CM Map Nat) s0 = some (rc, s) → GXD D s0.g (sarR nex.laz) → LL nex.laz s.g →
    liftS (forkL nex rc) s = some (x, s') → GXl s.g.re (sarR nex.laz) →
    CondFam g0 rid laz0 ((x.1.goal, [], γ) :: (x.2.goal, [], γ) ::
      (CGoalL.next (ofSure Sure.bunt) nex.th, R, pdG (some condPd) γ rc) :: Gs) s'
  /-- Track CU5 (CALC-COL, the switch `Cs = true`): `+collapse-lazy-atom` that answered a register and `+forl` with
  the test block (`%3`, `%5`) as ONE step, from the family at the collapse's start (in place of `collapse` and of
  `forl`'s use of `tail`, both FALSE as quantified alone).  Track CU9 (CALC-MS on the composites): at every measure
  under the stack tie, asked only where the soft map is NOT empty (at the empty one it is the theorem
  `condFam_colForlE`), so at the unary run it asks NOTHING.  What is missing there: a reason for the registers
  `+soft-ask` moves into a `req`. -/
  colForl : ∀ D : Comp.Gen Map → Nat → Nat,
    ColForlAt GenSf.g (fun m => liftS m) (CondFam g0 rid laz0) (collapseLazyAtomLS (Map := Map)) true
      Option.none D (softX fun _ => [])
      fun R Gs s => TieD (some (keyDK fun _ => false)) true R Gs D ∧ E s ∧ SoftNE s
  /-- Track CU5 (CALC-COL): the same with `%4`'s increment block (in place of `collapse` and `inc`).  Track CU9: as
  `colForl` (at the empty soft map the theorem `condFam_colIncE`). -/
  colInc : ∀ D : Comp.Gen Map → Nat → Nat,
    ColIncAt GenSf.g (fun m => liftS m) (CondFam g0 rid laz0) (collapseLazyAtomLS (Map := Map)) true
      Option.none D (softX fun _ => [])
      fun R Gs s => TieD (some (keyDK fun _ => false)) true R Gs D ∧ E s ∧ SoftNE s
  /-- Track CU8 (CALC-MS): asked only where the soft map is NOT empty (`SoftNE`; at the empty one it is the theorem
  `condFam_lazyShutE`), at every measure under the stack tie at the floor `keyDK`, from the run's state fact `E` and
  the history of the label `o` (the family at the state whose `+emit` made it). -/
  lazyShut : ∀ (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat)))
    (D : Comp.Gen Map → Nat → Nat), TieD (some (keyDK fun _ => false)) true R Gs D →
    KeepI GenSf.g (CondFam g0 rid laz0 ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs))
      (fun s => E s ∧ SoftNE s ∧ (LL laz s.g ∧ o + 1 = s.g.bo) ∧
        ∃ (s1 : GenSf Map) (G1 : CGoalL S) (γ1 : List Nat) (b : Blob),
          CondFam g0 rid laz0 ((G1, laz :: R, γ1) :: Gs) s1 ∧ liftS (emit b : CM Map Nat) s1 = some (o, s))
      (sarR laz) (lazyShutS (Map := Map) o laz) D (softX fun _ => [])
      (fun l => CondFam g0 rid laz0 ((CGoalL.next l0 (jmp0 o), l :: R, γ) :: Gs))
  /-- `+kerf` (FALSE as quantified at a soft lazy block, U14 3).  Track CU8 (CALC-MS): asked only where the soft map
  is NOT empty (at the empty one it is the theorem `condFam_kerfE`), at every measure under the stack tie. -/
  kerf : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))), NoA nex.th →
    ∀ D : Comp.Gen Map → Nat → Nat, TieD (some (keyDK fun _ => false)) true R Gs D →
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs)) (fun s => E s ∧ SoftNE s ∧ LL nex.laz s.g)
      (sarR nex.laz) (kerfS (Map := Map) nex) D (softX fun _ => [])
      (fun x => CondFam g0 rid laz0 ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs))
  /-- Track CU8 (CALC-MS): asked only where the soft map is NOT empty (at the empty one it is the theorem
  `condFam_medeE`), at every measure under the stack tie. -/
  mede : ∀ (th : Jmp) (som : Noun) (laz : Lazy S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))),
    NoA th → ∀ D : Comp.Gen Map → Nat → Nat, TieD (some (keyDK fun _ => false)) true R Gs D →
    KeepI GenSf.g (CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs)) (fun s => E s ∧ SoftNE s) (sarR laz)
      (medeLS (Map := Map) th som laz) D (softX fun _ => [])
      (fun o => CondFam g0 rid laz0 ((CGoalL.next (ofSure Sure.bunt) (jmp0 o), R, γ) :: Gs))
  /-- Track CU8 (CALC-MS): at the calculus' switch `Sm = true` and the floor `keyDK`: at every measure under the
  stack tie, with the two branch trees' registers in the potential and the count at the branch starts in the history
  (`SectBD`). -/
  sect : ∀ (laz : Lazy S) (s0 : GenSf Map) (nex0 nex1 : NextL S) (l0 l1 : Lazy S) (th0 th1 : Jmp) (rb : List Nat)
    (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : List Nat) (R : List (Lazy S)) (γ : List Nat)
    (Gs : List (GEl S (List Nat))),
    True → True → PdStart (some condPd) (CondFam g0 rid laz0) (CGoalL.next laz th) R γ Gs s0 →
    ∀ D : Comp.Gen Map → Nat → Nat, TieD (some (keyDK fun _ => false)) true R Gs D →
    KeepI GenSf.g (CondFam g0 rid laz0
        ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs))
      (fun s => True → SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk
        (some (SectBD (some (keyDK fun _ => false)) (fun _ => []) (CondFam g0 rid laz0) l0 l1 th0 th1 nex1 γ0 γ1 th R
          γ Gs))) (sarR nex0.laz ++ sarR nex1.laz)
      (liftS (sect nex0 nex1 th0.there th1.there rb cb cw)) D (softX fun _ => [])
      (fun t => CondFam g0 rid laz0 ((CGoalL.pick (jmp0 t.2.1) (jmp0 t.2.2), t.1 :: R, γ) :: Gs))

/-- **The field `fork` of the family's bundle where the soft map is empty** (track CU8; CF1's `condFam_fork_gxd`):
`re` and `+fork` as one step, from the stack tie at the floor `keyDK` and the potential of the goal's tree at the
state before `re`: the test register is at that state's `re`, so it is defined in no block, a register of no tree of
the stack (`elsV_stackRegs`) and, the soft map empty, of no req need. -/
theorem condFam_forkE {g0 : Comp.Gen Map} {rid : Nat} {laz0 : Lazy S} {D : Comp.Gen Map → Nat → Nat} (nex : NextL S)
    (rc : Nat) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat)))
    (hT : TieD (some (keyDK fun _ => false)) true R Gs D) (s0 s : GenSf Map) (x : NextL S × NextL S) (s' : GenSf Map)
    (hc : CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs) s0) (hs : ¬ SoftNE s0)
    (e0 : liftS (re : CM Map Nat) s0 = some (rc, s)) (gx0 : GXD D s0.g (sarR nex.laz)) (hl : LL nex.laz s.g)
    (e : liftS (forkL nex rc) s = some (x, s')) :
    CondFam g0 rid laz0 ((x.1.goal, [], γ) :: (x.2.goal, [], γ) ::
      (CGoalL.next (ofSure Sure.bunt) nex.th, R, pdG (some condPd) γ rc) :: Gs) s' :=
  condFam_fork_gxd nex rc R γ Gs s0 s x s' hc e0 hl e hc.re (D := keyDK fun _ => false)
    (L := stackRegs R Gs ++ sarR nex.laz) (Nat.le_add_right _ _) (gxd_tieF hT gx0)
    (fun y hy => by
      rw [Classical.not_not.mp hs,
        show reqPot (HoonMap.empty : Map SoftCall) = ([] : List Nat) from mapPot_empty _] at hy
      exact absurd hy List.not_mem_nil)
    fun z y hy => by
      rcases List.mem_append.mp (elsV_stackRegs hy) with h | h
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _ h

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
    {E : GenSf Map → Prop} (h : CondStepOpen Rk g0 rid laz0 E) :
    KUStepsGS S Map (CondFam g0 rid laz0) (fun _ => []) (fun _ _ _ => True) True Rk false true (some condPd)
      (Sm := true) (Dl := some (keyDK fun _ => false)) (Nr := true) (Ns := true) (Fk := true) (Cs := true)
      (Ms := some E) where
  toKUBinI := ⟨condFam_past, condFam_copy,
    fun b sur rs G R γ Gs ri hb hj hd => condFam_tail b sur rs G R γ Gs ri hb hj (hd rfl)⟩
  same Gs := (kuStepsIS_condFam (Nw := false) Gs).toKUStepsI
  forl _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  colForl D r o reg tst rs laz th R γ Gs ri hn ht hr s0 s1 x s' i0 hg l0 gx0 e0 fa gx1 e := by
    by_cases hs : SoftNE s0
    · exact h.colForl D r o reg tst rs laz th R γ Gs ri hn ht hr s0 s1 x s' i0 ⟨hg.1, hg.2, hs⟩ l0 gx0 e0 fa gx1 e
    · exact condFam_colForlE r o reg tst rs laz th R γ Gs ri (fun q y n => (ht q y n).2) hg.1 s0 s1 x s' i0 hs gx0
        e0 e
  colInc D pro o laz th R γ Gs hn hb s0 s1 x s' i0 hg l0 gx0 e0 fa gx1 e := by
    by_cases hs : SoftNE s0
    · exact h.colInc D pro o laz th R γ Gs hn hb s0 s1 x s' i0 ⟨hg.1, hg.2, hs⟩ l0 gx0 e0 fa gx1 e
    · exact condFam_colIncE pro o laz th R γ Gs hg.1 s0 s1 x s' i0 hs gx0 e0 e
  split := condFam_split
  into := condFam_into
  simpleNext goal R γ Gs hg := condFam_simpleNext goal R γ Gs hg
  pastIf := condFam_pastIf
  lazyBound := condFam_lazyBound
  copyAll := condFam_copyAll
  leaf env sup nm goal region R γ Gs hn hg D hT s x s' p e i gx := by
    by_cases hs : SoftNE s
    · exact h.leaf env sup nm goal region R γ Gs hn hg D hT s x s' ⟨⟨p.1, hs⟩, p.2⟩ e i gx
    · refine condFam_leaf env sup nm goal region R γ Gs hn hg hT s x s' ⟨p.2, fun y _ hy => ?_⟩ e i gx
      rw [Classical.not_not.mp hs,
        show reqPot (HoonMap.empty : Map SoftCall) = ([] : List Nat) from mapPot_empty _] at hy
      exact absurd hy List.not_mem_nil
  hop b laz th R γ Gs hb hj hf := condFam_hop b laz th R γ Gs hb hj hf
  fork nex rc R γ Gs D hT s0 s x s' i p l e gx := by
    by_cases hs : SoftNE s0
    · exact h.fork nex rc R γ Gs D hT s0 s x s' i ⟨p.1, hs⟩ p.2.1 p.2.2 l e gx
    · exact condFam_forkE nex rc R γ Gs hT s0 s x s' i hs p.2.1 p.2.2 l e
  forkSure := condFam_forkSure
  hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs h1 h2 h3 h4 h5 h6 hG _ _ _ s y s1 n s' e0 e _ i :=
    condFam_hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs h1 h2 h3 h4 h5 h6 (hG rfl) s y s1 n s' e0 e i
  pastFork cod laz nom G R γ Gs := condFam_pastFork cod laz nom G R γ Gs
  rst {_ _ γ _} _ i := ⟨γ, i, trivial⟩
  ckAny _ _ γ := ⟨γ, trivial⟩
  sameS := kuStepsIS_condFam
  collapse _ _ _ _ := trivial
  lazyShut o laz l0 R γ Gs D hT s x s' p e i gx := by
    by_cases hs : SoftNE s
    · exact h.lazyShut o laz l0 R γ Gs D hT s x s' ⟨p.1, hs, p.2⟩ e i gx
    · exact condFam_lazyShutE (fun g y => Nat.le_trans (Nat.le_add_right _ _) (hT g y)) o laz l0 R γ Gs s x s'
        ⟨hs, p.2.2⟩ e i gx
  kerf nex R γ Gs hn D hT s x s' p e i gx := by
    by_cases hs : SoftNE s
    · exact h.kerf nex R γ Gs hn D hT s x s' ⟨p.1, hs, p.2⟩ e i gx
    · exact condFam_kerfE (fun g y => Nat.le_trans (Nat.le_add_right _ _) (hT g y)) nex R γ Gs hn s x s' hs e i gx
  softBond := condFam_softBond
  meanBond := condFam_meanBond
  mede th som laz R γ Gs hn D hT s x s' p e i gx := by
    by_cases hs : SoftNE s
    · exact h.mede th som laz R γ Gs hn D hT s x s' ⟨p.1, hs⟩ e i gx
    · exact condFam_medeE (fun g y => Nat.le_trans (Nat.le_add_right _ _) (hT g y)) th som laz R γ Gs hn s x s' hs e i gx
  sect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs h1 h2 i0 D hT _ :=
    h.sect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs h1 h2 i0 D hT
  leap _ _ _ _ _ _ _ _ _ _ hl i := condFam_leap hl i
  drop _ _ _ _ _ _ hn i := condFam_drop hn i
  brn b rc y n R γ Gs hb hj := condFam_brn rfl b rc R γ Gs (fun _ p => p.1) hb hj

/-- **`RunCondV` of an n-ary run** (track U12; track U15: at C11's switches, from `RG` and the goal's jump fit at the
start): `kurs_run` at `CondFam s.g rid laz` from the stack of the goal alone with no mark (`condFam_start`), its end by
`CondFam.runCondV`.  Track CU8: the run counts at `keyDK` under the stack tie (`kurs_runCn` at `dFam_keyDK`, `Sm =
true`), from the potential of the goal's tree at `keyDK`. -/
theorem condFam_runLCS2 (h : ∀ g0 rid laz0, CondStepOpen (S := S) (Map := Map) runLCS2 g0 rid laz0)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (q : Nomm) (laz : Lazy S) (th : Jmp)
    (rb : List Nat) (rid : Nat) (s s' : GenSf Map) (nex : NextL S)
    (e : runLCS2 env snd sup q (CGoalL.next laz th) rb s = some (nex, s')) (hth : NoA th) (hl : LL laz s.g)
    (hx : GXD (keyDK fun _ => false) s.g (sarR laz)) (hg : RG s.g) (hf : JFit s.g th) :
    RunCondV s.g s'.g laz rid nex (some (reqPot s'.soft)) :=
  CondFam.runCondV ((kurs_runCn dFam_keyDK (fun K => dAx_keyDK K) (fun K => kuSteps_keyDK K)
    (fun K => kuStepsS (dAx_keyDK K)) (gFam_condFam s.g rid laz) cnOK_true (h s.g rid laz).steps env snd (fun _ => false)
    q sup trivial [] [] [] []
    (tieD_nil fun f e g y => by have := DLo.le (Df := keyDK) f e (fun _ => false) g y; simp only [addD]; omega)
    (CGoalL.next laz th) rb (goalJ_next hth) s nex s' hl e).2.2.2.2
    (condFam_start rfl (fun e he => hl.2 e he) hg (fun e he j hj => by
      rw [List.mem_singleton] at he; subst he
      simp only [goalJmps, List.mem_singleton] at hj; subst hj; exact hf)
      fun e he => by rw [List.mem_singleton] at he; subst he; rfl)
    (fun y => by have := hx y; simpa [addD, sarG] using this))

/-- **`RunCondV` of a unary run** (track U12): `kur_runH` likewise, with the call blocks' `MonoKeep`.  Track CU1: at
C11's switches (`kur_runHAdd`, C16), from `CondStepOpen runKH` as the n-ary side.  Track CU7: from the start potential
of `RunCondAt`; the run counts at `keyDK` (`dFam_keyDK`, as `di_luFin`), so `MonoKeep` is asked above that floor,
where it is a theorem (`monoKeep_condFam`).  Track CU8: under the stack tie (`Sm = true`), from the record at the
unary run's state fact (the soft map is empty), so `kerf` and `lazyShut` are not asked. -/
theorem condFam_runKH
    (h : ∀ g0 rid laz0, CondStepOpen (S := S) (Map := Map) runKH g0 rid laz0 (fun s => ¬ SoftNE s))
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
    (fun K => kuStepsS (dAx_keyDK K)) (noRing env) (fun _ => rfl) snd (fun _ => false) q sup [] [] [] []
    (tieD_nil fun f e g y => by have := DLo.le (Df := keyDK) f e (fun _ => false) g y; simp only [addD]; omega)
    (CGoalL.next laz th) rb (goalJ_next hth) s.g nex s'.g hl e1).2.2.2.2
    (condFam_start rfl (fun e he => hl.2 e he) hg (fun e he j hj => by
      rw [List.mem_singleton] at he; subst he
      simp only [goalJmps, List.mem_singleton] at hj; subst hj; exact hf)
      fun e he => by rw [List.mem_singleton] at he; subst he; rfl)
    (fun y => by have := gxd_right hx y; simpa [addD, sarG] using this))

/-- **`RunCondAt` on the n-ary side** (track U12): a theorem under `CondStepOpen` (track U15: at C11's switches; its
start's `RG` and `RunPre`'s jump fit are `RunCondAt`'s own premises). -/
theorem runCondAt_runLCS2 (h : ∀ g0 rid laz0, CondStepOpen (S := S) (Map := Map) runLCS2 g0 rid laz0) :
    RunCondAt (S := S) (Map := Map) runLCS2 :=
  fun env snd sup q laz th rb rid s s' nex _ e hg pre hl hx =>
    condFam_runLCS2 h env snd sup q laz th rb rid s s' nex e (pre.args laz th rfl) hl (gxd_right hx) hg
      pre.fit.1

/-- **`RunCondAt` on the unary side** (track U12; track CU1: under `CondStepOpen runKH`, as the n-ary side). -/
theorem runCondAt_runKH
    (h : ∀ g0 rid laz0, CondStepOpen (S := S) (Map := Map) runKH g0 rid laz0 (fun s => ¬ SoftNE s)) :
    RunCondAt (S := S) (Map := Map) runKH :=
  fun env snd sup q laz th rb rid s s' nex _ e hg pre hl hx =>
    condFam_runKH h env snd sup q laz th rb rid s s' nex e (pre.args laz th rfl) hl hx hg pre.fit.1

#check @CondStepOpen
#check @condFam_forkE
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
