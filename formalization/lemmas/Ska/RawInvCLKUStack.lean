import lemmas.Ska.RawInvCLKURunS
import lemmas.Ska.DownParVFork

/-!
# The run over a goal stack: the interface and two consumers (track G1)

The calculus (`RawInvCLKURun.lean`, `RawInvCLKURunS.lean`) offers, for an invariant `I` indexed by the
stack of goals with riders (`List (GEl S) → GenSf Map → Prop`, the running goal on top; track G1b):
* `kurRG π I Gs rp`: a run of `rp` from `goal` starts at `I (goal :: Gs)` and ends at `I (x.goal :: Gs)`
  (`kurT`'s post-invariant `J`); `kurR` is its instance at a constant family and `Gs = []`.
* `GFam I`: `perm` (the stack's order is not read).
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
def NonEmptyG (Gs : List (GEl S)) (_ : GenSf Map) : Prop := Gs ≠ []

theorem gFam_nonEmpty : GFam (S := S) (NonEmptyG (Map := Map)) :=
  ⟨fun _ hp h => by
    intro e
    subst e
    exact h (List.eq_nil_of_length_eq_zero (by rw [hp.length_eq]; rfl)),
   fun _ _ => List.cons_ne_nil _ _, fun _ _ => List.cons_ne_nil _ _⟩

theorem kuStepsGS_nonEmpty : KUStepsGS S Map (NonEmptyG (Map := Map)) where
  past _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  neutral _ _ _ _ _ _ _ := fun _ _ _ _ _ i _ => i
  fork _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  sect _ _ _ _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  pastFork _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  tail _ _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  copy _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  lazyShut _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  pot := softPot_nil

/-- **`%6` on `%next` at the non-empty stack**: the case lemma of the calculus at a goal-indexed
invariant, from runs of the three sub-terms over every stack and riders. -/
theorem kurs_sixNextFork_nonEmpty {Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat} (Fm : DFam Df) {K : Nat → Bool}
    (Dx : DAx (Map := Map) (Df K)) (St : KUSteps S Map (Df K)) (Ss : ∀ K, KUStepsS S Map (Df K)) (cod : Bell → Option Bool)
    {rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)}
    (hp : ∀ R Gs, kurRG (Map := Map) GenSf.g NonEmptyG R Gs rp (Df K) NoA (softX fun _ => []))
    (hq : ∀ K R Gs, kurRG (Map := Map) GenSf.g NonEmptyG R Gs rq (Df K) NoA (softX fun _ => []))
    (hr : ∀ R Gs, kurRG (Map := Map) GenSf.g NonEmptyG R Gs rr (Df K) NoA (softX fun _ => [])) (hpa : RunJ NoA rp)
    (p : Nomm) (laz : Lazy S) (th : Jmp) (region : List Nat) (R : List (Lazy S)) (Gs : List (GEl S)) :
    kurT GenSf.g (NonEmptyG ((CGoalL.next laz th, R) :: Gs)) (fun s => LL laz s.g) (sarR laz)
      (sixNextForkCS cod rp rq rr p laz th region) (fun x s => LG x.goal s.g) (fun x => sarR x.laz) (Df K)
      (softX fun _ => []) (fun x => NonEmptyG ((x.goal, R) :: Gs)) :=
  kurs_sixNextFork Fm Dx St Ss gFam_nonEmpty kuStepsGS_nonEmpty cod hp hq hr hpa p laz th region R Gs

/-! ## The fields at C8's signature `DI Gs s` -/

/-- **The steps over a stack from their elementary forms** (the consumer's checklist): for a
goal-indexed `DI` over stack elements with riders (`GEl`), each field of `KUStepsGS` as a premise over
one run of the step, from a state where `DI` holds at the stack before and the step's input registers
are distinct and below `re` (`GXl`: the potential at `noD`), to `DI` at the stack after.  C8's fillers:
`fork` from `downParV_forkStack`, `sect` from `downParV_sect` and `DownParV.up`, `copy` / `pastFork` /
`lazyShut` from `DownParV.mono` / `.up` with `mem_stackV`, `neutral` from `downParV_qm` /
`downParV_fresh`, `tail` from `.mono` and a fresh label, `past` from `.up` (a fresh hop or the same tree). -/
theorem kuStepsGS_of {DI : List (GEl S) → GenSf Map → Prop} {Rq : Map SoftCall → List Nat}
    (hneutral : ∀ (Gs : List (GEl S)) {α : Type} {P : Comp.Gen Map → Prop} {ri : List Nat} {m : CM Map α}, NC m →
      (∀ g x g', P g → m g = some (x, g') → g.re ≤ g'.re ∧ g.bo ≤ g'.bo) →
      ∀ (s : GenSf Map) x s', P s.g → liftS m s = some (x, s') → DI Gs s → GXl s.g.re ri → DI Gs s')
    (hpast : ∀ (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) (R : List (Lazy S))
      (Gs : List (GEl S)), NoA nex.th → ∀ (s : GenSf Map) x s', LL nex.laz s.g → liftS (pastL cod nex nom region) s = some (x, s') →
      DI ((nex.goal, R) :: Gs) s → GXl s.g.re (sarR nex.laz) → DI ((x.goal, R) :: Gs) s')
    (hfork : ∀ (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (Gs : List (GEl S)) (s : GenSf Map) x s', LL nex.laz s.g →
      liftS (forkL nex rc) s = some (x, s') → DI ((nex.goal, R) :: Gs) s → GXl s.g.re (sarR nex.laz) →
      DI ((x.1.goal, []) :: (x.2.goal, []) :: (CGoalL.next (ofSure Sure.bunt) nex.th, R) :: Gs) s')
    (hsect : ∀ (nex0 nex1 : NextL S) (o0 o1 : Nat) (rb : List Nat) (cb cw : Map (Nat × List Nat)) (th : Jmp)
      (R : List (Lazy S)) (Gs : List (GEl S)) (s : GenSf Map) x s', liftS (sect nex0 nex1 o0 o1 rb cb cw) s = some (x, s') →
      DI ((nex0.goal, []) :: (nex1.goal, []) :: (CGoalL.next (ofSure Sure.bunt) th, R) :: Gs) s →
      DI ((CGoalL.next x.1 th, R) :: Gs) s')
    (hpastFork : ∀ (cod : Bell → Option Bool) (laz : Lazy S) (nom : Nomm) (th : Jmp) (R : List (Lazy S)) (Gs : List (GEl S))
      (s : GenSf Map) x s', liftS (liftO (pastFork cod laz nom) : CM Map (Lazy S)) s = some (x, s') →
      DI ((CGoalL.next laz th, R) :: Gs) s → DI ((CGoalL.next x th, R) :: Gs) s')
    (htail : ∀ (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S))
      (Gs : List (GEl S)), b.par = [] → (∀ j ∈ getJmps b.fin, NoA j) →
      ∀ (s : GenSf Map) o s', liftS (emit b : CM Map Nat) s = some (o, s') → DI ((G, R) :: Gs) s →
      DI ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R) :: Gs) s')
    (hcopy : ∀ (first : NextL S) (second : Lazy S) (R : List (Lazy S)) (Gs : List (GEl S)), NoA first.th →
      ∀ (s : GenSf Map) x s', LL first.laz s.g ∧ LL second s.g → liftS (copyL first second) s = some (x, s') →
      DI ((first.goal, second :: R) :: Gs) s → GXl s.g.re (sarR first.laz ++ sarR second) → DI ((x.goal, R) :: Gs) s')
    (hlazyShut : ∀ (o : Nat) (laz : Lazy S) (G : CGoalL S) (R : List (Lazy S)) (Gs : List (GEl S)) (s : GenSf Map) x s',
      LL laz s.g → lazyShutS o laz s = some (x, s') → DI ((G, laz :: R) :: Gs) s → GXl s.g.re (Rq s.soft ++ sarR laz) →
      DI ((G, x :: R) :: Gs) s')
    (hpot : SoftPot Rq) : KUStepsGS S Map DI Rq where
  past cod nex nom region R Gs hj := keepI_ofGXl fun s x s' p e i gx => hpast cod nex nom region R Gs hj s x s' p e i gx
  neutral Gs _ _ _ _ hb hr := keepI_ofGXl fun s x s' p e i gx => hneutral Gs hb hr s x s' p e i gx
  fork nex rc R Gs := keepI_ofGXl fun s x s' p e i gx => hfork nex rc R Gs s x s' p e i gx
  sect nex0 nex1 o0 o1 rb cb cw th R Gs := fun s x s' _ e i _ => hsect nex0 nex1 o0 o1 rb cb cw th R Gs s x s' e i
  pastFork cod laz nom th R Gs := fun s x s' _ e i _ => hpastFork cod laz nom th R Gs s x s' e i
  tail b sur rs G R Gs hb hj := fun s x s' _ e i _ => htail b sur rs G R Gs hb hj s x s' e i
  copy first second R Gs hj := keepI_ofGXl fun s x s' p e i gx => hcopy first second R Gs hj s x s' p e i gx
  lazyShut o laz G R Gs := fun s x s' p e i gx => hlazyShut o laz G R Gs s x s' p e i (gxl_of_gxd gx)
  pot := hpot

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
