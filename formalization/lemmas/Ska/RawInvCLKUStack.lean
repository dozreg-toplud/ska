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
   fun _ _ => List.cons_ne_nil _ _, fun _ _ => List.cons_ne_nil _ _, fun _ _ _ => List.cons_ne_nil _ _⟩

/-- The steps keep a non-empty stack non-empty (every stack after a step that changes it is a cons). -/
theorem kuStepsGS_nonEmpty : KUStepsGS S Map (NonEmptyG (Map := Map)) where
  past _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  copy _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  tail _ _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  same _ := ⟨fun _ _ => fun _ _ _ _ _ i _ => i, fun _ _ => fun _ _ _ _ _ i _ => i⟩
  sameS _ := ⟨⟨fun _ _ => fun _ _ _ _ _ i _ => i, fun _ _ => fun _ _ _ _ _ i _ => i⟩, fun _ _ _ _ _ _ i _ => i,
    fun _ _ _ _ i => i, fun _ _ _ _ _ _ _ i => i, softPot_nil⟩
  split _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  into _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  simpleNext _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  pastIf _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  lazyBound _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  copyAll _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  leaf _ _ _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  hop _ _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  fork _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  forkSure _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  sect _ _ _ _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  join _ _ _ _ _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  pastFork _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  lazyShut _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  kerf _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  softBond _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  mede _ _ _ _ _ _ := fun _ _ _ _ _ _ _ => List.cons_ne_nil _ _
  leap _ _ _ _ _ _ _ _ _ _ _ := List.cons_ne_nil _ _
  drop _ _ _ _ _ _ _ := List.cons_ne_nil _ _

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

/-- **The steps over a stack from their elementary forms** (the consumer's checklist; track G1c: every
step of the whole run, `kurs_run`): for a goal-indexed `DI` over stack elements with riders (`GEl`), each
field of `KUStepsGS` as a premise over one run of the step, from a state where `DI` holds at the stack
before and the step's input registers are distinct and below `re` (`GXl`: the potential at `noD`; the
soft steps also `Rq` of the soft map), to `DI` at the stack after; the steps that keep the stack are a
state-invariant bundle `KUStepsIS` at every stack (`hsame`); `leap` and `drop` are laws of `DI`.  The
report of track G1c (section 7) lists, per field, what C8 (`RunEndDPV`) and O49 (`DefFirst`) fill it
with. -/
theorem kuStepsGS_of {DI : List (GEl S) → GenSf Map → Prop} {Rq : Map SoftCall → List Nat}
    (hsame : ∀ Gs, KUStepsIS S Map (DI Gs) Rq)
    (hpast : ∀ (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) (R : List (Lazy S))
      (Gs : List (GEl S)), NoA nex.th → ∀ (s : GenSf Map) x s', LL nex.laz s.g → liftS (pastL cod nex nom region) s = some (x, s') →
      DI ((nex.goal, R) :: Gs) s → GXl s.g.re (sarR nex.laz) → DI ((x.goal, R) :: Gs) s')
    (hcopy : ∀ (first : NextL S) (second : Lazy S) (R : List (Lazy S)) (Gs : List (GEl S)), NoA first.th →
      ∀ (s : GenSf Map) x s', LL first.laz s.g ∧ LL second s.g → liftS (copyL first second) s = some (x, s') →
      DI ((first.goal, second :: R) :: Gs) s → GXl s.g.re (sarR first.laz ++ sarR second) → DI ((x.goal, R) :: Gs) s')
    (htail : ∀ (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S))
      (Gs : List (GEl S)), b.par = [] → (∀ j ∈ getJmps b.fin, NoA j) →
      ∀ (s : GenSf Map) o s', liftS (emit b : CM Map Nat) s = some (o, s') → DI ((G, R) :: Gs) s →
      DI ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R) :: Gs) s')
    (hsplit : ∀ (nex : NextL S) (R : List (Lazy S)) (Gs : List (GEl S)), NoA nex.th → ∀ (s : GenSf Map) x s',
      LL nex.laz s.g → liftS (splitL nex) s = some (x, s') → DI ((nex.goal, R) :: Gs) s → GXl s.g.re (sarR nex.laz) →
      DI ((CGoalL.next x.1 (jmp0 x.2.2), x.2.1 :: R) :: Gs) s')
    (hinto : ∀ (nex : NextL S) (axe : Nat) (R : List (Lazy S)) (Gs : List (GEl S)), NoA nex.th → ∀ (s : GenSf Map) x s',
      LL nex.laz s.g → liftS (intoL nex axe) s = some (x, s') → DI ((nex.goal, R) :: Gs) s → GXl s.g.re (sarR nex.laz) →
      DI ((CGoalL.next x.2.1 (jmp0 x.2.2), x.1 :: R) :: Gs) s')
    (hsimpleNext : ∀ (goal : CGoalL S) (R : List (Lazy S)) (Gs : List (GEl S)), GoalJ NoA goal → ∀ (s : GenSf Map) x s',
      LG goal s.g → liftS (simpleNextL goal) s = some (x, s') → DI ((goal, R) :: Gs) s → GXl s.g.re (sarG goal) →
      DI ((x.goal, R) :: Gs) s')
    (hpastIf : ∀ (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) (R : List (Lazy S))
      (Gs : List (GEl S)), NoA nex.th → ∀ (s : GenSf Map) x s', LL nex.laz s.g → liftS (pastIfL snd nex nom region) s = some (x, s') →
      DI ((nex.goal, R) :: Gs) s → GXl s.g.re (sarR nex.laz) → DI ((x.goal, R) :: Gs) s')
    (hlazyBound : ∀ (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (Gs : List (GEl S)), NoA nex.th →
      ∀ (s : GenSf Map) x s', LL nex.laz s.g → liftS (Comp.lazyBound nex region) s = some (x, s') →
      DI ((nex.goal, R) :: Gs) s → GXl s.g.re (sarR nex.laz) → DI ((x.goal, R) :: Gs) s')
    (hcopyAll : ∀ (nex : NextL S) (bys : List (Lazy S)) (R : List (Lazy S)) (Gs : List (GEl S)), NoA nex.th →
      ∀ (s : GenSf Map) x s', (LG nex.goal s.g ∧ ∀ b ∈ bys, LL b s.g) → liftS (copyAll nex bys) s = some (x, s') →
      DI ((nex.goal, bys ++ R) :: Gs) s → GXl s.g.re (sarR nex.laz ++ bys.flatMap sarR) → DI ((x.goal, R) :: Gs) s')
    (hleaf : ∀ (env : CallEnv) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat) (R : List (Lazy S))
      (Gs : List (GEl S)), ((∃ ax, nm = Nomm.n0 ax) ∨ ∃ k, nm = Nomm.n1 k ∧ ∀ laz th, goal ≠ CGoalL.next laz th) →
      GoalJ NoA goal → ∀ (s : GenSf Map) x s', LG goal s.g → liftS (runLC env sup nm goal region) s = some (x, s') →
      DI ((goal, R) :: Gs) s → GXl s.g.re (sarG goal) → DI ((x.goal, R) :: Gs) s')
    (hhop : ∀ (b : Blob) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (Gs : List (GEl S)), b.par = [] →
      (∀ j ∈ getJmps b.fin, NoA j) → b.fin = Termin.hop th → ∀ (s : GenSf Map) o s', liftS (emit b : CM Map Nat) s = some (o, s') →
      DI ((CGoalL.next laz th, R) :: Gs) s → DI ((CGoalL.next laz (jmp0 o), R) :: Gs) s')
    (hfork : ∀ (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (Gs : List (GEl S)) (s : GenSf Map) x s', LL nex.laz s.g →
      liftS (forkL nex rc) s = some (x, s') → DI ((nex.goal, R) :: Gs) s → GXl s.g.re (sarR nex.laz) →
      DI ((x.1.goal, []) :: (x.2.goal, []) :: (CGoalL.next (ofSure Sure.bunt) nex.th, R) :: Gs) s')
    (hforkSure : ∀ (laz : Lazy S) (th : Jmp) (o0 o1 : Nat) (R : List (Lazy S)) (Gs : List (GEl S)),
      noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true → ∀ (s : GenSf Map) x s',
      liftS (forkSure laz.sure th.there o0 o1 : CM Map (Sure S × Sure S)) s = some (x, s') →
      DI ((CGoalL.next laz th, R) :: Gs) s → GXl s.g.re (flattenNeed laz.sure.ned) →
      DI ((CGoalL.next (ofSure x.1) (jmp0 o0), []) :: (CGoalL.next (ofSure x.2) (jmp0 o1), []) ::
        (CGoalL.next (ofSure Sure.bunt) th, R) :: Gs) s')
    (hsect : ∀ (nex0 nex1 : NextL S) (o0 o1 : Nat) (rb : List Nat) (cb cw : Map (Nat × List Nat)) (th : Jmp)
      (R : List (Lazy S)) (Gs : List (GEl S)) (s : GenSf Map) x s', liftS (sect nex0 nex1 o0 o1 rb cb cw) s = some (x, s') →
      DI ((nex0.goal, []) :: (nex1.goal, []) :: (CGoalL.next (ofSure Sure.bunt) th, R) :: Gs) s →
      DI ((CGoalL.pick (jmp0 x.2.1) (jmp0 x.2.2), x.1 :: R) :: Gs) s')
    (hjoin : ∀ (b : Blob) (l0 l1 : Lazy S) (y : Nat) (th1 : Jmp) (G : CGoalL S) (R : List (Lazy S)) (Gs : List (GEl S)),
      b.par = [] → (∀ j ∈ getJmps b.fin, NoA j) → b.fin = Termin.hop th1 → ∀ (s : GenSf Map) n s',
      liftS (emit b : CM Map Nat) s = some (n, s') →
      DI ((CGoalL.next l0 (jmp0 y), []) :: (CGoalL.next l1 th1, []) :: (G, R) :: Gs) s →
      DI ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R) :: Gs) s')
    (hpastFork : ∀ (cod : Bell → Option Bool) (laz : Lazy S) (nom : Nomm) (G : CGoalL S) (R : List (Lazy S))
      (Gs : List (GEl S)) (s : GenSf Map) x s', liftS (liftO (pastFork cod laz nom) : CM Map (Lazy S)) s = some (x, s') →
      DI ((G, laz :: R) :: Gs) s → DI ((G, x :: R) :: Gs) s')
    (hlazyShut : ∀ (o : Nat) (laz : Lazy S) (G : CGoalL S) (R : List (Lazy S)) (Gs : List (GEl S)) (s : GenSf Map) x s',
      LL laz s.g → lazyShutS o laz s = some (x, s') → DI ((G, laz :: R) :: Gs) s → GXl s.g.re (Rq s.soft ++ sarR laz) →
      DI ((G, x :: R) :: Gs) s')
    (hkerf : ∀ (nex : NextL S) (R : List (Lazy S)) (Gs : List (GEl S)), NoA nex.th → ∀ (s : GenSf Map) x s',
      kerfS nex s = some (x, s') → DI ((nex.goal, R) :: Gs) s → GXl s.g.re (Rq s.soft ++ sarR nex.laz) →
      DI ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R) :: Gs) s')
    (hsoftBond : ∀ (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (Gs : List (GEl S)), NoA nex.th →
      ∀ (s : GenSf Map) x s', Comp.softBond nex region s = some (x, s') → DI ((nex.goal, R) :: Gs) s →
      GXl s.g.re (Rq s.soft ++ sarR nex.laz) → DI ((x.goal, R) :: Gs) s')
    (hmede : ∀ (th : Jmp) (som : Noun) (laz : Lazy S) (R : List (Lazy S)) (Gs : List (GEl S)), NoA th →
      ∀ (s : GenSf Map) o s', medeLS th som laz s = some (o, s') → DI ((CGoalL.next laz th, R) :: Gs) s →
      GXl s.g.re (Rq s.soft ++ sarR laz) → DI ((CGoalL.next (ofSure Sure.bunt) (jmp0 o), R) :: Gs) s')
    (hleap : ∀ (laz rest : Lazy S) (q r : Nomm) (bys : List (Lazy S)) (th : Jmp) (R : List (Lazy S)) (Gs : List (GEl S))
      (s : GenSf Map), leap laz q r = some (some (rest, bys)) → DI ((CGoalL.next laz th, R) :: Gs) s →
      DI ((CGoalL.next rest th, bys ++ R) :: Gs) s)
    (hdrop : ∀ (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (Gs : List (GEl S)) (s : GenSf Map),
      noneEquivalentL laz = true → DI ((CGoalL.next laz th, R) :: Gs) s →
      DI ((CGoalL.next (ofSure Sure.bunt) th, R) :: Gs) s) : KUStepsGS S Map DI Rq where
  past cod nex nom region R Gs hj := keepI_ofGXl fun s x s' p e i gx => hpast cod nex nom region R Gs hj s x s' p e i gx
  copy first second R Gs hj := keepI_ofGXl fun s x s' p e i gx => hcopy first second R Gs hj s x s' p e i gx
  tail b sur rs G R Gs hb hj := fun s x s' _ e i _ => htail b sur rs G R Gs hb hj s x s' e i
  same Gs := (hsame Gs).toKUStepsI
  sameS := hsame
  split nex R Gs hj := keepI_ofGXl fun s x s' p e i gx => hsplit nex R Gs hj s x s' p e i gx
  into nex axe R Gs hj := keepI_ofGXl fun s x s' p e i gx => hinto nex axe R Gs hj s x s' p e i gx
  simpleNext goal R Gs hg := keepI_ofGXl fun s x s' p e i gx => hsimpleNext goal R Gs hg s x s' p e i gx
  pastIf snd nex nom region R Gs hj := keepI_ofGXl fun s x s' p e i gx => hpastIf snd nex nom region R Gs hj s x s' p e i gx
  lazyBound nex region R Gs hj := keepI_ofGXl fun s x s' p e i gx => hlazyBound nex region R Gs hj s x s' p e i gx
  copyAll nex bys R Gs hj := keepI_ofGXl fun s x s' p e i gx => hcopyAll nex bys R Gs hj s x s' p e i gx
  leaf env sup nm goal region R Gs hn hg :=
    keepI_ofGXl fun s x s' p e i gx => hleaf env sup nm goal region R Gs hn hg s x s' p e i gx
  hop b laz th R Gs hb hj hf := fun s x s' _ e i _ => hhop b laz th R Gs hb hj hf s x s' e i
  fork nex rc R Gs := keepI_ofGXl fun s x s' p e i gx => hfork nex rc R Gs s x s' p e i gx
  forkSure laz th o0 o1 R Gs hn := keepI_ofGXl fun s x s' _ e i gx => hforkSure laz th o0 o1 R Gs hn s x s' e i gx
  sect nex0 nex1 o0 o1 rb cb cw th R Gs := fun s x s' _ e i _ => hsect nex0 nex1 o0 o1 rb cb cw th R Gs s x s' e i
  join b l0 l1 y th1 G R Gs hb hj hf := fun s x s' _ e i _ => hjoin b l0 l1 y th1 G R Gs hb hj hf s x s' e i
  pastFork cod laz nom G R Gs := fun s x s' _ e i _ => hpastFork cod laz nom G R Gs s x s' e i
  lazyShut o laz G R Gs := fun s x s' p e i gx => hlazyShut o laz G R Gs s x s' p e i (gxl_of_gxd gx)
  kerf nex R Gs hj := fun s x s' _ e i gx => hkerf nex R Gs hj s x s' e i (gxl_of_gxd gx)
  softBond nex region R Gs hj := fun s x s' _ e i gx => hsoftBond nex region R Gs hj s x s' e i (gxl_of_gxd gx)
  mede th som laz R Gs hj := fun s x s' _ e i gx => hmede th som laz R Gs hj s x s' e i (gxl_of_gxd gx)
  leap := hleap
  drop := hdrop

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
