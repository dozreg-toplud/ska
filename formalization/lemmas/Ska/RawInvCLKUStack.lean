import lemmas.Ska.RawInvCLKURunS
import lemmas.Ska.DownParVFork

/-!
# The run over a goal stack: the interface and two consumers (track G1)

The calculus (`RawInvCLKURun.lean`, `RawInvCLKURunS.lean`) offers, for an invariant `I` indexed by the
stack of goals with riders and a ghost (`List (GEl S Γ) → GenSf Map → Prop`, the running goal on top;
track G1b; G1d: the ghost `γ : Γ`):
* `kurRG π I R γ Gs rp`: a run of `rp` from `goal` starts at `I ((goal, R, γ) :: Gs)` and ends at
  `I ((x.goal, R, γ) :: Gs)` (`kurT`'s post-invariant `J`); `kurR` is its instance at a constant family,
  `Γ = Unit` and `R = Gs = []`.
* `GFam I`: `perm` (the stack's order is not read), the riders' laws, and the ghost's `enter`, `leave`
  (every sub-run of `kurs_run` runs in a frame, `kurRG_frame`) and `reset` (`%6`'s branches).
* `KUStepsGS I Rq` (`KUStepsG` lifted by `liftS`, `+lazy-shut`, the soft map's potential): one
  field per step with the stack before and after it.
* `kurs_sixNextFork`: the case `%6` on `%next` over the stack, each branch recursing on its pushed
  goal (branch 1 over branch 0's goal, branch 0 over branch 1's result).

This file tests the interface twice.
* `NonEmptyG`: a goal-indexed invariant that reads the stack (it is not empty); `gFam_nonEmpty`,
  `kuStepsGS_nonEmpty`, and `kurs_sixNextFork` at it.
* `kuStepsGS_of`: the fields of `KUStepsGS` at any `DI : List (CGoalL S) → GenSf Map → Prop` (C8's
  `DI Gs s`), each as a named premise in its elementary form (at `noD` the potential is `GXl`), so a
  consumer fills them one by one from its own lemmas.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## A goal-indexed invariant that reads the stack -/

/-- **The stack is not empty.** -/
def NonEmptyG {Γ : Type} (Gs : List (GEl S Γ)) (_ : GenSf Map) : Prop := Gs ≠ []

theorem gFam_nonEmpty {Γ : Type} : GFam (S := S) (Γ := Γ) (NonEmptyG (Map := Map)) :=
  ⟨fun _ hp h => by
    intro e
    subst e
    exact h (List.eq_nil_of_length_eq_zero (by rw [hp.length_eq]; rfl)),
   fun _ _ => List.cons_ne_nil _ _, fun _ _ => List.cons_ne_nil _ _, fun _ _ _ => List.cons_ne_nil _ _,
   fun {_ _ γ0 _} _ _ => ⟨γ0, List.cons_ne_nil _ _⟩, fun _ _ => List.cons_ne_nil _ _,
   fun {_ _ γ _} _ _ => ⟨γ, List.cons_ne_nil _ _⟩⟩

/-- The steps keep a non-empty stack non-empty (every stack after a step that changes it is a cons). -/
theorem kuStepsGS_nonEmpty {Γ : Type} : KUStepsGS (Γ := Γ) S Map (NonEmptyG (Map := Map)) where
  past _ _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  copy _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  tail _ _ _ _ _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  same _ := ⟨fun _ _ => fun _ _ _ _ _ i _ => i, fun _ _ _ => fun _ _ _ _ _ i _ => i⟩
  sameS _ := ⟨⟨fun _ _ => fun _ _ _ _ _ i _ => i, fun _ _ _ => fun _ _ _ _ _ i _ => i⟩, fun _ _ _ _ _ _ _ i _ => i,
    fun _ _ _ _ _ i => i, fun _ _ _ _ _ _ _ _ i => i, softPot_nil⟩
  forl _ _ _ _ _ _ _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  collapse _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  split _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  into _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  simpleNext _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  pastIf _ _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  lazyBound _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  copyAll _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  leaf _ _ _ _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  hop _ _ _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  fork _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  forkSure _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  sect _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  hopJoin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := List.cons_ne_nil _ _
  pastFork _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  lazyShut _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  kerf _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  softBond _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  meanBond _ _ _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  mede _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  leap _ _ _ _ _ _ _ _ _ _ _ _ := List.cons_ne_nil _ _
  drop _ _ _ _ _ _ _ _ := List.cons_ne_nil _ _
  rst {_ _ γ _} _ _ := ⟨γ, List.cons_ne_nil _ _, trivial⟩
  ckAny _ _ γ := ⟨γ, trivial⟩

/-- **`%6` on `%next` at the non-empty stack**: the case lemma of the calculus at a goal-indexed
invariant, from runs of the three sub-terms over every stack and riders. -/
theorem kurs_sixNextFork_nonEmpty {Γ : Type} {Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat} (Fm : DFam Df) {K : Nat → Bool}
    (Dx : DAx (Map := Map) (Df K)) (St : KUSteps S Map (Df K)) (Ss : ∀ K, KUStepsS S Map (Df K)) (cod : Bell → Option Bool)
    {rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)}
    (hp : ∀ R γ Gs, kurRG (Map := Map) GenSf.g (NonEmptyG (Γ := Γ)) R γ Gs rp (Df K) NoA (softX fun _ => []))
    (hq : ∀ K R γ Gs, kurRG (Map := Map) GenSf.g (NonEmptyG (Γ := Γ)) R γ Gs rq (Df K) NoA (softX fun _ => []))
    (hr : ∀ R γ Gs, kurRG (Map := Map) GenSf.g (NonEmptyG (Γ := Γ)) R γ Gs rr (Df K) NoA (softX fun _ => [])) (hpa : RunJ NoA rp)
    (p : Nomm) (laz : Lazy S) (th : Jmp) (region : List Nat) (hth : NoA th) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) :
    kurT GenSf.g (NonEmptyG ((CGoalL.next laz th, R, γ) :: Gs)) (fun s => LL laz s.g) (sarR laz)
      (sixNextForkCS cod rp rq rr p laz th region) (fun x s => LG x.goal s.g) (fun x => sarR x.laz) (Df K)
      (softX fun _ => []) (fun x => NonEmptyG ((x.goal, R, γ) :: Gs)) :=
  kurs_sixNextFork Fm Dx St Ss gFam_nonEmpty kuStepsGS_nonEmpty cod (fun F R γ Gs => kurRG_addD (hp R γ Gs) F)
    (fun K F R γ Gs => kurRG_addD (hq K R γ Gs) F) (fun F R γ Gs => kurRG_addD (hr R γ Gs) F) hpa False.elim p laz th region
    hth R γ Gs trivial

/-! ## The fields at C8's signature `DI Gs s` -/

/-- **The steps over a stack from their elementary forms** (the consumer's checklist; track G1c: every
step of the whole run, `kurs_run`): for a goal-indexed `DI` over stack elements with riders (`GEl`), each
field of `KUStepsGS` as a premise over one run of the step, from a state where `DI` holds at the stack
before and the step's input registers are distinct and below `re` (`GXl`: the potential at `noD`; the
soft steps also `Rq` of the soft map), to `DI` at the stack after; the steps that keep the stack are a
state-invariant bundle `KUStepsIS` at every stack (`hsame`); `leap` and `drop` are laws of `DI`.  Track C9:
`+sect` reads the `cond` its branch ghosts recorded (`Ck γ1 cb`, `Ck γ0 cw`), which `hrst` lets a ghost
record where a `%6` branch starts (`hck`: some ghost records each `cond`); track C9i: with the branch's goal,
whose target is the end `+sect` joins.  Track C9c: `hsame` is at the
class `NCR` (the neutral steps keep `RG`) with the flag `False`; `+forl` (`hforl`, at a label `ForlAt`; track CU1:
the one step `forlTestO` with the test's register and block, `forlTest_of_parts` for a family that keeps the three
steps one by one) and `+collapse-lazy-atom` (`hcollapse`) are asked on the top goal.  The
report of track G1c (section 7) lists, per field, what C8 (`RunEndDPV`) and O49 (`DefFirst`) fill it
with.  Track U4: at any run kind `Rk` of the `%6` branches (`SixHist`; `runLCS2` on the n-ary side, the
whole-subject run on the unary side).  Track C9z: the switch `Sm` (implicit, fixed by the expected type; `false`
at every caller so far, where `hsect` is the old premise): at `true` `hsect` also receives the measure `D`, the stack
tie `TieD Dl true R Gs D` and `GXD D` of the run's potential `softX Rq` and the two trees (the field's form at `true`,
`KUStepsGS.sectK`).  Track C16 (O51w 3): `hsame` at any class `C` that the bundle's class gives (`hC`; by default `NCR`,
`NCRh.ncr`, as before); at the switch `Ns = true` (implicit, fixed by the expected type) the bundle's class is the run's own
steps (`SameStep`), so `hsame` may be at O51w's `NeuDF` (`dfGS_sameS`), `hC` from `SameStep m → NeuDF m` (the six
`neuDF_*`).  Track CU1 (CALC-ENT, the ask of DF1), every switch implicit and fixed by the expected type, the premises
the old ones at the defaults: the ghost laws `Pd` (`+fork`'s mark until `brn`: `hbrn`) and `Hg` (the hint pair: `hepil`,
`hprol`, `hprolBond`) and the op predicate `Op` (each block premise has `BlobOk true b _ Op`, which is `b.par = []` at
`none`) are no longer fixed; `Pm` marks the pending element of `+fork` and `+fork-sure` until `+sect` (`pmG`); at
`Fk = true` `hfork` is over `re` and `+fork` (the family at the state before `re`); `hhopJoin` is given the top
predicate `Tp` (`GFam`) of the ghosts `γ1` and `γ` (the family holds it of the top's ghost `γ0` itself).  Track DF2
(CALC-DF): `hhopJoin`'s parked element has the ghost `pkG Tp Pm γ`, and `hpark` (asked only under a top predicate) parks
it. -/
theorem kuStepsGS_of {Γ : Type} {DI : List (GEl S Γ) → GenSf Map → Prop} {Rq : Map SoftCall → List Nat}
    {Rk : SixRunK S Map} {Nw : Bool} {Sm : Bool}
    {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
    {Ns : Bool} {C : ∀ α : Type, CM Map α → Prop}
    {Pd : Option (Γ → Nat → Γ)} {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)}
    {Pm : Option (Γ → Γ)} {Tp : Option (Γ → Prop)} {Fk : Bool} {Oh : Option (Γ → List Nat → Γ)}
    {Dl : Option (Comp.Gen Map → Nat → Nat)} {Sq : Option (GenSf Map → Prop)}
    (hsame : ∀ Gs, KUStepsIS S Map (DI Gs) Rq C False Nw)
    (hforl : ∀ (r o : Nat) (reg : Option Nat) (tst : Nat → Jmp → Jmp → Termin) (rs : List (Sure S)) (laz : Lazy S)
      (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA th → (∀ q y n, getJmps (tst q y n) = [y, n]) →
      ∀ (s : GenSf Map) x s', ForlAt o th s.g →
      (∀ q ∈ reg.toList ++ rs.flatMap (fun t => flattenNeed t.ned), q < s.g.re) →
      forlTestO (fun m => liftS m) r o reg tst s = some (x, s') →
      DI ((CGoalL.next laz th, R, γ) :: Gs) s → GXl s.g.re [r] →
      DI ((CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), rs.map ofSure ++ R, γ) :: Gs) s')
    (hcollapse : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s',
      LL nex.laz s.g → collapseLazyAtomLS nex s = some (x, s') → DI ((nex.goal, R, γ) :: Gs) s → GXl s.g.re (Rq s.soft ++ sarR nex.laz) →
      DI ((nex.goal, R, γ) :: Gs) s')
    (hpast : ∀ (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)), NoA nex.th → ∀ (s : GenSf Map) x s', LL nex.laz s.g → liftS (pastL cod nex nom region) s = some (x, s') →
      DI ((nex.goal, R, γ) :: Gs) s → GXl s.g.re (sarR nex.laz) → DI ((x.goal, R, γ) :: Gs) s')
    (hcopy : ∀ (first : NextL S) (second : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA first.th →
      ∀ (s : GenSf Map) x s', LL first.laz s.g ∧ LL second s.g → liftS (copyL first second) s = some (x, s') →
      DI ((first.goal, second :: R, γ) :: Gs) s → GXl s.g.re (sarR first.laz ++ sarR second) → DI ((x.goal, R, γ) :: Gs) s')
    (htail : OhOff Oh (∀ (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)), BlobOk true b Option.none Op → (∀ j ∈ getJmps b.fin, NoA j) →
      ∀ (s : GenSf Map) o s', TailJ G b s.g → (∀ o, ∀ q ∈ tailRegs (sur o) (rs o), q < s.g.re) →
      liftS (emit b : CM Map Nat) s = some (o, s') → DI ((G, R, γ) :: Gs) s →
      DI ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs) s'))
    (hsplit : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th → ∀ (s : GenSf Map) x s',
      LL nex.laz s.g → liftS (splitL nex) s = some (x, s') → DI ((nex.goal, R, γ) :: Gs) s → GXl s.g.re (sarR nex.laz) →
      DI ((CGoalL.next x.1 (jmp0 x.2.2), x.2.1 :: R, γ) :: Gs) s')
    (hinto : ∀ (nex : NextL S) (axe : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th → ∀ (s : GenSf Map) x s',
      LL nex.laz s.g → liftS (intoL nex axe) s = some (x, s') → DI ((nex.goal, R, γ) :: Gs) s → GXl s.g.re (sarR nex.laz) →
      DI ((CGoalL.next x.2.1 (jmp0 x.2.2), x.1 :: R, γ) :: Gs) s')
    (hsimpleNext : ∀ (goal : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), GoalJ NoA goal → ∀ (s : GenSf Map) x s',
      LG goal s.g → liftS (simpleNextL goal) s = some (x, s') → DI ((goal, R, γ) :: Gs) s → GXl s.g.re (sarG goal) →
      DI ((x.goal, R, γ) :: Gs) s')
    (hpastIf : ∀ (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)), NoA nex.th → ∀ (s : GenSf Map) x s', LL nex.laz s.g → liftS (pastIfL snd nex nom region) s = some (x, s') →
      DI ((nex.goal, R, γ) :: Gs) s → GXl s.g.re (sarR nex.laz) → DI ((x.goal, R, γ) :: Gs) s')
    (hlazyBound : ∀ (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
      ∀ (s : GenSf Map) x s', LL nex.laz s.g → liftS (Comp.lazyBound nex region) s = some (x, s') →
      DI ((nex.goal, R, γ) :: Gs) s → GXl s.g.re (sarR nex.laz) → DI ((x.goal, R, γ) :: Gs) s')
    (hcopyAll : ∀ (nex : NextL S) (bys : List (Lazy S)) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
      ∀ (s : GenSf Map) x s', (LG nex.goal s.g ∧ ∀ b ∈ bys, LL b s.g) → liftS (copyAll nex bys) s = some (x, s') →
      DI ((nex.goal, bys ++ R, γ) :: Gs) s → GXl s.g.re (sarR nex.laz ++ bys.flatMap sarR) → DI ((x.goal, R, γ) :: Gs) s')
    (hleaf : ∀ (env : CallEnv) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)), ((∃ ax, nm = Nomm.n0 ax) ∨ ∃ k, nm = Nomm.n1 k ∧ ∀ laz th, goal ≠ CGoalL.next laz th) →
      GoalJ NoA goal → ∀ (s : GenSf Map) x s', LG goal s.g → liftS (runLC env sup nm goal region) s = some (x, s') →
      DI ((goal, R, γ) :: Gs) s → GXl s.g.re (sarG goal) → DI ((x.goal, R, γ) :: Gs) s')
    (hhop : OhOff Oh (∀ (b : Blob) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), BlobOk true b Option.none Op →
      (∀ j ∈ getJmps b.fin, NoA j) → b.fin = Termin.hop th → ∀ (s : GenSf Map) o s', liftS (emit b : CM Map Nat) s = some (o, s') →
      DI ((CGoalL.next laz th, R, γ) :: Gs) s → DI ((CGoalL.next laz (jmp0 o), R, γ) :: Gs) s'))
    (hfork : ∀ (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), SmSel Fk
      (∀ (s : GenSf Map) x s', LL nex.laz s.g →
      liftS (forkL nex rc) s = some (x, s') → DI ((nex.goal, R, γ) :: Gs) s → GXl s.g.re (sarR nex.laz) →
      DI ((x.1.goal, [], γ) :: (x.2.goal, [], γ) ::
        (CGoalL.next (ofSure Sure.bunt) nex.th, R, pmG Pm (pdG Pd γ rc)) :: Gs) s')
      (∀ (s0 s : GenSf Map) x s', DI ((nex.goal, R, γ) :: Gs) s0 → liftS (re : CM Map Nat) s0 = some (rc, s) →
      LL nex.laz s.g → liftS (forkL nex rc) s = some (x, s') → GXl s.g.re (sarR nex.laz) →
      DI ((x.1.goal, [], γ) :: (x.2.goal, [], γ) ::
        (CGoalL.next (ofSure Sure.bunt) nex.th, R, pmG Pm (pdG Pd γ rc)) :: Gs) s'))
    (hforkSure : ∀ (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA th →
      noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true → ∀ (s : GenSf Map) x s',
      forkSureO (fun m => liftS m) laz.sure th.there s = some (x, s') →
      DI ((CGoalL.next laz th, R, γ) :: Gs) s → GXl s.g.re (flattenNeed laz.sure.ned) →
      DI ((CGoalL.next (ofSure x.2.1) (jmp0 x.1.1), [], γ) :: (CGoalL.next (ofSure x.2.2) (jmp0 x.1.2), [], γ) ::
        (CGoalL.next (ofSure Sure.bunt) th, R, pmG Pm γ) :: Gs) s')
    (hsect : SmSel Sm (∀ (laz : Lazy S) (s0 : GenSf Map) (nex0 nex1 : NextL S) (l0 l1 : Lazy S) (th0 th1 : Jmp) (rb : List Nat)
      (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s',
      Ck γ1 (CGoalL.next l1 th1) cb → Ck γ0 (CGoalL.next l0 th0) cw → PdStart Pd DI (CGoalL.next laz th) R γ Gs s0 →
      SqSel Sq s (SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk (some (SectBD Dl Rq DI l0 l1 th0 th1 nex1 γ0 γ1 th R (pmG Pm γ) Gs))) →
      liftS (sect nex0 nex1 th0.there th1.there rb cb cw) s = some (x, s') →
      DI ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, pmG Pm γ) :: Gs) s →
      DI ((CGoalL.pick (jmp0 x.2.1) (jmp0 x.2.2), x.1 :: R, γ) :: Gs) s')
      (∀ (laz : Lazy S) (s0 : GenSf Map) (nex0 nex1 : NextL S) (l0 l1 : Lazy S) (th0 th1 : Jmp) (rb : List Nat)
      (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
      (D : Comp.Gen Map → Nat → Nat), TieD Dl true R Gs D → DlSel Dl D (∀ (s : GenSf Map) x s',
      Ck γ1 (CGoalL.next l1 th1) cb → Ck γ0 (CGoalL.next l0 th0) cw → PdStart Pd DI (CGoalL.next laz th) R γ Gs s0 →
      SqSel Sq s (SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk (some (SectBD Dl Rq DI l0 l1 th0 th1 nex1 γ0 γ1 th R (pmG Pm γ) Gs))) →
      liftS (sect nex0 nex1 th0.there th1.there rb cb cw) s = some (x, s') →
      DI ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, pmG Pm γ) :: Gs) s →
      GXD D s.g (softX Rq s ++ (sarR nex0.laz ++ sarR nex1.laz)) →
      DI ((CGoalL.pick (jmp0 x.2.1) (jmp0 x.2.2), x.1 :: R, γ) :: Gs) s')))
    (hhopJoin : ∀ (b0 b : Blob) (l0 l1 : Lazy S) (th0 th1 : Jmp) (G : CGoalL S) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)), BlobOk true b0 Option.none Op → (∀ j ∈ getJmps b0.fin, NoA j) → b0.fin = Termin.hop th0 → BlobOk true b Option.none Op →
      (∀ j ∈ getJmps b.fin, NoA j) → b.fin = Termin.hop th1 →
      (∀ laz th, G ≠ CGoalL.next laz th) → b0.body = [] → b.body = [] → ∀ (s : GenSf Map) y s1 n s',
      liftS (emit b0 : CM Map Nat) s = some (y, s1) → liftS (emit b : CM Map Nat) s1 = some (n, s') →
      TpOn Tp (∃ sp : GenSf Map, DI ((G, R, γ) :: Gs) sp ∧ DI ((G, [], γ1) :: (G, [], γ) :: (G, R, pkG Tp Pm γ) :: Gs) sp ∧
        sp.g.bo ≤ s.g.bo ∧ sp.g.re ≤ s.g.re ∧
        ∃ (s4 : GenSf Map) (nex1 nex0 : NextL S), rjK Rk G sp nex1 s4 nex0 s ∧ nex1.goal = CGoalL.next l1 th1 ∧
          nex0.goal = CGoalL.next l0 th0 ∧ DI ((G, [], γ0) :: (nex1.goal, [], γ1) :: (G, R, pkG Tp Pm γ) :: Gs) s4) →
      DI ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, pkG Tp Pm γ) :: Gs) s →
      TpImp Tp γ1 (TpImp Tp γ (DI ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs) s')))
    (hpastFork : ∀ (cod : Bell → Option Bool) (laz : Lazy S) (nom : Nomm) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)) (s : GenSf Map) x s', liftS (liftO (pastFork cod laz nom) : CM Map (Lazy S)) s = some (x, s') →
      DI ((G, laz :: R, γ) :: Gs) s → DI ((G, x :: R, γ) :: Gs) s')
    (hlazyShut : ∀ (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s',
      LL laz s.g → lazyShutS o laz s = some (x, s') → DI ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs) s →
      GXl s.g.re (Rq s.soft ++ sarR laz) → DI ((CGoalL.next l0 (jmp0 o), x :: R, γ) :: Gs) s')
    (hkerf : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th → ∀ (s : GenSf Map) x s',
      LL nex.laz s.g → kerfS nex s = some (x, s') → DI ((nex.goal, R, γ) :: Gs) s → GXl s.g.re (Rq s.soft ++ sarR nex.laz) →
      DI ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) s')
    (hsoftBond : NewOn (!Nw) (∀ (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
      ∀ (s : GenSf Map) x s', Comp.softBond nex region s = some (x, s') → DI ((nex.goal, R, γ) :: Gs) s →
      GXl s.g.re (Rq s.soft ++ sarR nex.laz) → DI ((x.goal, R, γ) :: Gs) s'))
    (hmeanBond : NewOn (!Nw) (∀ (prol : Nat) (b : Bell) (subNed : Need) (t : Nat) (aux : Option (Nat × Noun)) (region : List Nat)
      (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s', meanBondS (S := S) (Map := Map) prol b subNed t aux region s = some (x, s') →
      DI ((CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol), R, γ) :: Gs) s →
      GXl s.g.re (Rq s.soft ++ sarR (ofSure (⟨subNed, HoonSet.empty⟩ : Sure S))) → DI ((x.goal, R, γ) :: Gs) s'))
    (hmede : ∀ (th : Jmp) (som : Noun) (laz : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA th →
      ∀ (s : GenSf Map) o s', medeLS th som laz s = some (o, s') → DI ((CGoalL.next laz th, R, γ) :: Gs) s →
      GXl s.g.re (Rq s.soft ++ sarR laz) → DI ((CGoalL.next (ofSure Sure.bunt) (jmp0 o), R, γ) :: Gs) s')
    (hleap : ∀ (laz rest : Lazy S) (q r : Nomm) (bys : List (Lazy S)) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
      (s : GenSf Map), leap laz q r = some (some (rest, bys)) → DI ((CGoalL.next laz th, R, γ) :: Gs) s →
      DI ((CGoalL.next rest th, bys ++ R, γ) :: Gs) s)
    (hdrop : ∀ (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map),
      noneEquivalentL laz = true → DI ((CGoalL.next laz th, R, γ) :: Gs) s →
      DI ((CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s)
    (hrst : ∀ (g : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map), DI ((g, R, γ) :: Gs) s →
      ∃ γ', DI ((g, R, γ') :: Gs) s ∧ Ck γ' g s.g.cond)
    (hck : ∀ (g : CGoalL S) (c : Map (Nat × List Nat)) (γ : Γ), ∃ γ', Ck γ' g c)
    (htailBond : NewOn Nw (∀ (b : Blob) (c : Option SoftCall) (sur : Sure S) (region ri : List Nat) (G : CGoalL S)
      (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), BlobOk true b c Op → (∀ j ∈ getJmps b.fin, NoA j) → NewFit b c →
      ∀ (s : GenSf Map) x s', TailJ G b s.g → NewLab c s.g → EpilHist DI Rk c s →
      tailBondS (Map := Map) b c sur region s = some (x, s') →
      DI ((G, R, γ) :: Gs) s → GXl s.g.re (Rq s.soft ++ (ri ++ sarR (ofSure sur))) → DI ((x.goal, R, γ) :: Gs) s') :=
      by exact trivial)
    (hC : ∀ (α : Type) (m : CM Map α), NCRh true m Op false Option.none Ns → C α m := by exact fun _ _ h => NCRh.ncr h)
    (hepil : HgOn Hg (∀ (op : Pole) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), HintEpil op →
    NoA th → KeepI GenSf.g (DI ((CGoalL.next laz th, R, γ) :: Gs)) (fun s => OkSel Option.none s.g [op] True) [] (liftS (emit ⟨[], [op], Termin.hop th⟩ : CM Map Nat))
      noD (fun _ => []) (fun o => DI ((CGoalL.next laz (jmp0 o), R, hgG Hg γ op) :: Gs))) := by exact trivial)
    (hprol : HgOn Hg (∀ (op : Pole) (t : Jmp) (sur : Nat → Sure S) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (ri : List Nat), HintEpil op → NoA t →
    KeepI GenSf.g (DI ((G, R, hgG Hg γ op) :: Gs))
      (fun s => OkSel Option.none s.g [hintPush op] (TailJ G ⟨[], [hintPush op], Termin.hop t⟩ s.g ∧ TailR sur (fun _ => []) ri s.g)) ri
      (liftS (emit ⟨[], [hintPush op], Termin.hop t⟩ : CM Map Nat)) noD (fun _ => [])
      (fun o => DI ((CGoalL.next (ofSure (sur o)) (jmp0 o), R, γ) :: Gs))) := by exact trivial)
    (hprolBond : HgOn Hg (∀ (op : Pole) (t : Jmp) (c : Option SoftCall) (sur : Sure S) (region ri : List Nat) (G : CGoalL S)
      (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), HintEpil op → NoA t → NewFit ⟨[], [hintPush op], Termin.hop t⟩ c →
    NewSur c sur →
    KeepI GenSf.g (DI ((G, R, hgG Hg γ op) :: Gs))
      (fun s => OkSel Option.none s.g [hintPush op] (TailJ G ⟨[], [hintPush op], Termin.hop t⟩ s.g ∧ NewLab c s.g ∧ (True → EpilHist DI Rk c s)))
      (ri ++ sarR (ofSure sur)) (tailBondS (Map := Map) ⟨[], [hintPush op], Termin.hop t⟩ c sur region) noD (softX Rq)
      (fun x => DI ((x.goal, R, γ) :: Gs))) := by exact trivial)
    (hbrn : PdOn Pd (SmSel false (∀ (b : Blob) (rc : Nat) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
    BlobOk true b Option.none Op → (∀ j ∈ getJmps b.fin, NoA j) →
    KeepI GenSf.g (DI ((G, R, pdG Pd γ rc) :: Gs))
      (fun s => OkSel Option.none s.g b.body (TailJ G b s.g ∧ TailR (fun _ => (⟨Need.this rc, HoonSet.empty⟩ : Sure S)) (fun _ => []) [rc] s.g)) [rc]
      (liftS (emit b : CM Map Nat)) noD (fun _ => [])
      (fun o => DI ((CGoalL.next (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o), R, γ) :: Gs)))
    (∀ (b : Blob) (rc : Nat) (y n : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
    BlobOk true b Option.none Op → (∀ j ∈ getJmps b.fin, NoA j) →
    KeepI GenSf.g (DI ((CGoalL.pick y n, R, pdG Pd γ rc) :: Gs))
      (fun s => OkSel Option.none s.g b.body (TailJ (CGoalL.pick (S := S) y n) b s.g ∧ TailR (fun _ => (⟨Need.this rc, HoonSet.empty⟩ : Sure S)) (fun _ => []) [rc] s.g)) [rc]
      (liftS (emit b : CM Map Nat)) noD (fun _ => [])
      (fun o => DI ((CGoalL.next (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o), R, γ) :: Gs)))) := by exact trivial)
    (hpark : ∀ {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} (s : GenSf Map),
      (∀ laz th, G ≠ CGoalL.next laz th) → DI ((G, R, γ) :: Gs) s →
      TpOn Tp (DI ((G, [], γ) :: (G, [], γ) :: (G, R, pmG Pm γ) :: Gs) s) := by exact fun _ _ _ => trivial)
    (hohRe : OhOn Oh (∀ (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (toke : Nat)
      (s' : GenSf Map), liftS (re : CM Map Nat) s = some (toke, s') → DI ((G, R, γ) :: Gs) s →
      DI ((G, R, ohG Oh γ [toke]) :: Gs) s') := by exact trivial)
    (hohNeed : OhOn Oh (∀ (bNed : NeedOrd) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map)
      (subNed : Need) (s' : GenSf Map), liftS (needOrdAllocRegs bNed : CM Map Need) s = some (subNed, s') →
      DI ((G, R, γ) :: Gs) s → DI ((G, R, ohG Oh γ (flattenNeed subNed)) :: Gs) s') := by exact trivial)
    (hepilO : OhOn Oh (∀ (op : Pole) (l : List Nat) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)), HintEpil op → NoA th → aliasDst op = none → (∀ z, OpsRF [op] z → z ∈ l) →
      ∀ (s : GenSf Map) (o : Nat) (s' : GenSf Map), liftS (emit ⟨[], [op], Termin.hop th⟩ : CM Map Nat) s = some (o, s') →
      DI ((CGoalL.next laz th, R, ohG Oh γ l) :: Gs) s →
      DI ((CGoalL.next laz (jmp0 o), R, hgG Hg γ op) :: Gs) s') := by exact trivial)
    (hhopO : OhOn Oh (∀ (b : Blob) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
      BlobOk true b Option.none Op → (∀ j ∈ getJmps b.fin, NoA j) → b.fin = Termin.hop th → RegFree b.body →
      ∀ (s : GenSf Map) o s', liftS (emit b : CM Map Nat) s = some (o, s') →
      DI ((CGoalL.next laz th, R, γ) :: Gs) s → DI ((CGoalL.next laz (jmp0 o), R, γ) :: Gs) s') := by exact trivial)
    (htailO : OhOn Oh (∀ (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S))
      (γ : Γ) (Gs : List (GEl S Γ)) (ls : List (List Nat)), BlobOk true b Option.none Op → (∀ j ∈ getJmps b.fin, NoA j) →
      TailSite G b sur rs ls.flatten ∨ (Pd = none ∨ Hg = none ∨ Nw = false) →
      ∀ (s : GenSf Map) o s', TailJ G b s.g → TailJE G b s.g ∨ (Pd = none ∨ Hg = none ∨ Nw = false) →
      (∀ o, ∀ q ∈ tailRegs (sur o) (rs o), q < s.g.re) →
      liftS (emit b : CM Map Nat) s = some (o, s') → DI ((G, R, ohGs Oh γ ls) :: Gs) s →
      DI ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs) s') := by exact trivial)
    (hincO : OhOn Oh (∀ (arg pro o : Nat) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
      BlobOk true ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ Option.none Op →
      ∀ (s : GenSf Map) o' s', TailJ G ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ s.g → arg < s.g.re →
      liftS (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ : CM Map Nat) s = some (o', s') →
      DI ((G, R, ohG Oh γ [arg]) :: Gs) s →
      DI ((CGoalL.next (ofSure (lazyReg arg)) (jmp0 o'), R, γ) :: Gs) s') := by exact trivial)
    (hohOff : OhOn Oh (∀ (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (l : List Nat) (s : GenSf Map),
      DI ((G, R, ohG Oh γ l) :: Gs) s → DI ((G, R, γ) :: Gs) s) := by exact trivial) :
    KUStepsGS S Map DI Rq Ck True Rk Nw true Pd Sm Op Hg (Dl := Dl) (Ns := Ns) (Pm := Pm) (Tp := Tp) (Fk := Fk) (Oh := Oh) (Sq := Sq) where
  past cod nex nom region R γ Gs hj := keepI_ofGXl fun s x s' p e i gx => hpast cod nex nom region R γ Gs hj s x s' p e i gx
  copy first second R γ Gs hj := keepI_ofGXl fun s x s' p e i gx => hcopy first second R γ Gs hj s x s' p e i gx
  tail b sur rs G R γ Gs ri hb hj _ := by
    cases Oh with
    | none =>
      exact keepI_ofGXl fun s x s' p e i gx =>
        htail b sur rs G R γ Gs hb hj s x s' p.1 (fun o q hq => (p.2 o q hq).elim (gx.2 q) id) e i
    | some f => exact trivial
  tailO := htailO.imp fun h b sur rs G R γ Gs ri ls hb hj _ hs => keepI_ofGXl fun s x s' p e i gx =>
    h b sur rs G R γ Gs ls hb hj hs s x s' p.1 p.2.2 (fun o q hq => (p.2.1 o q hq).elim (gx.2 q) id) e i
  incO := hincO.imp fun h arg pro o G R γ Gs ri hb _ _ => keepI_ofGXl fun s x s' p e i gx =>
    h arg pro o G R γ Gs hb s x s' p.1
      ((p.2 0 arg (by simp [tailRegs, lazyReg, flattenNeed])).elim (gx.2 arg) id) e i
  ohOff := hohOff
  same Gs := ((hsame Gs).weak hC id).toKUStepsI
  sameS Gs := (hsame Gs).weak hC id
  forl r o reg tst rs laz th R γ Gs ri hn ht := keepI_ofGXl fun s x s' p e i gx =>
    hforl r o reg tst rs laz th R γ Gs hn (fun q y n => (ht q y n).2) s x s' p.1
      (fun q hq => gx.2 q (List.mem_cons_of_mem _ (p.2 q hq))) e i
      ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun q hq => gx.2 q (by
        rw [List.mem_singleton] at hq; subst hq; exact List.mem_cons_self ..)⟩
  collapse nex R γ Gs := fun s x s' p e i gx => hcollapse nex R γ Gs s x s' p e i (gxl_of_gxd gx)
  split nex R γ Gs hj := keepI_ofGXl fun s x s' p e i gx => hsplit nex R γ Gs hj s x s' p e i gx
  into nex axe R γ Gs hj := keepI_ofGXl fun s x s' p e i gx => hinto nex axe R γ Gs hj s x s' p e i gx
  simpleNext goal R γ Gs hg := keepI_ofGXl fun s x s' p e i gx => hsimpleNext goal R γ Gs hg s x s' p e i gx
  pastIf snd nex nom region R γ Gs hj := keepI_ofGXl fun s x s' p e i gx => hpastIf snd nex nom region R γ Gs hj s x s' p e i gx
  lazyBound nex region R γ Gs hj := keepI_ofGXl fun s x s' p e i gx => hlazyBound nex region R γ Gs hj s x s' p e i gx
  copyAll nex bys R γ Gs hj := keepI_ofGXl fun s x s' p e i gx => hcopyAll nex bys R γ Gs hj s x s' p e i gx
  leaf env sup nm goal region R γ Gs hn hg :=
    keepI_ofGXl fun s x s' p e i gx => hleaf env sup nm goal region R γ Gs hn hg s x s' p e i gx
  hop b laz th R γ Gs hb hj hf := by
    cases Oh with
    | none => exact fun s x s' _ e i _ => hhop b laz th R γ Gs hb hj hf s x s' e i
    | some f => exact fun s x s' p e i _ => hhopO b laz th R γ Gs hb hj hf p s x s' e i
  fork nex rc R γ Gs := by
    have h := hfork nex rc R γ Gs
    cases Fk
    · exact keepI_ofGXl fun s x s' p e i gx => h s x s' p e i gx
    · exact h
  forkSure laz th R γ Gs hth hn := keepI_ofGXl fun s x s' _ e i gx => hforkSure laz th R γ Gs hth hn s x s' e i gx
  sect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs c1 c0 d0 := by
    cases Sm
    · exact fun s x s' p e i _ =>
        hsect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs s x s' c1 c0 d0 (p.imp fun h => h trivial) e i
    · exact fun D hT => (hsect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs D hT).imp
        fun h s x s' p e i gx => h s x s' c1 c0 d0 (p.imp fun h => h trivial) e i gx
  hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs h1 h2 h3 h4 h5 h6 _ := hhopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs h1 h2 h3 h4 h5 h6
  park := hpark
  pastFork cod laz nom G R γ Gs := fun s x s' _ e i _ => hpastFork cod laz nom G R γ Gs s x s' e i
  lazyShut o laz G R γ Gs := fun s x s' p e i gx => hlazyShut o laz G R γ Gs s x s' p.1 e i (gxl_of_gxd gx)
  kerf nex R γ Gs hj := fun s x s' p e i gx => hkerf nex R γ Gs hj s x s' p e i (gxl_of_gxd gx)
  softBond nex region R γ Gs hj := fun s x s' p e i gx =>
    p.1.use hsoftBond nex region R γ Gs hj s x s' e i (gxl_of_gxd gx)
  meanBond prol b subNed t aux region R γ Gs := fun s x s' p e i gx =>
    p.use hmeanBond prol b subNed t aux region R γ Gs s x s' e i (gxl_of_gxd gx)
  tailBond := htailBond.map fun h b c sur region ri G R γ Gs hb hj hc _ s x s' p e i gx =>
    h b c sur region ri G R γ Gs hb hj hc s x s' p.1 p.2.1 (p.2.2 trivial) e i (gxl_of_gxd gx)
  mede th som laz R γ Gs hj := fun s x s' _ e i gx => hmede th som laz R γ Gs hj s x s' e i (gxl_of_gxd gx)
  leap := hleap
  drop := hdrop
  rst {g R γ Gs} s i := hrst g R γ Gs s i
  ckAny := hck
  epil := hepil
  ohRe := hohRe
  ohNeed := hohNeed
  epilO := hepilO.imp fun h op l laz th R γ Gs he hn ha hrd s x s' _ e i _ => h op l laz th R γ Gs he hn ha hrd s x s' e i
  prol := hprol
  prolBond := hprolBond
  brn := hbrn

#check @NonEmptyG
#check @gFam_nonEmpty
#check @kuStepsGS_nonEmpty
#check @kurs_sixNextFork_nonEmpty
#check @kuStepsGS_of
#print axioms kurs_sixNextFork_nonEmpty
#print axioms kuStepsGS_of

end Raw
end SkaModel
end Formalization
