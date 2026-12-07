import lemmas.Ska.RawInvCLKUKey
import lemmas.Ska.RawInvCLKURunM
import lemmas.Ska.SccLoopSoftEq
import lemmas.Ska.RunAsserts
import lemmas.Ska.RawStCases
import lemmas.Ska.RawInvCLRunLD

/-!
# The whole-subject run's own steps at a measure (track U2, 2026-12-07)

`runLCH env snd true` (`+compile-unary`'s run) is the second instance of the run calculus
(`RawInvCLKU*`): its shared cases are the texts `consG`, `n3G`, ... at the identity lift, whose count
lemmas (`kur_consG`, ...) are generic.  Its own steps are read here, at every measure `D` (`DAx`):

* **`kurT_ofSimS`**: a count of a soft step at the constant invariant, its pre and post read on the
  `Gen` part, is the count of every `CM` step it simulates (`SimS`, from the empty soft map).  So the
  soft run's lemmas count the `CM` steps they simulate: `+kerf` with its register out (`kur_kerfReg`,
  from `kurs_kerfS`), `+collapse-lazy-atom` with its `+forl` label (`kur_collapseForl`, from
  `KUStepsGS.collapseK`), the `%6` tail `finM` (`kur_finM`, from `kurs_finS`; `finS_sim`).
* The direct call with `mono` `&` (`callPathDM`), which the soft run never makes: `+mono-try-call`'s
  loop (`kur_monoTryLoopD`: each register of the need defined once), the call blocks
  (`kur_monoBlocksD`: the goal's tree consumed by `+kerf`, the kerned register defined by the merge
  block, the fresh `sub-pes` out), **`kur_callPathDM`**.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Soft counts read on `CM` -/

/-- **A count of the soft run read on `CM`** through a simulation from the empty soft map (`SimS`; at
`le` only where the `CM` step answers): the constant invariant, pre and post read on the `Gen` part, no
soft potential.  `kur_ofSimS` is the instance at `P`, `Q` true and `le` false. -/
theorem kurT_ofSimS {α : Type} {m : CMS Map α} {n : CM Map α} {le : Bool} {P : Comp.Gen Map → Prop}
    {ri : List Nat} {Q : α → Comp.Gen Map → Prop} {ro : α → List Nat} {D : Comp.Gen Map → Nat → Nat}
    (h : kurT GenSf.g (fun _ => True) (fun s => P s.g) ri m (fun x s => Q x s.g) ro D (softX (Map := Map) fun _ => []))
    (hs : SimS m n le) : kurT id (fun _ => True) P ri n Q ro D := by
  intro g x g' p e
  have e' : m (GenSf.ofGen g) = some (x, GenSf.ofGen g') := by
    cases le
    · rw [hs g, e]; rfl
    · exact hs g (x, g') e
  obtain ⟨l, b, c, q, -⟩ := h _ _ _ p e'
  refine ⟨l, b, fun y => ?_, q, fun _ _ => trivial⟩
  have := c y
  simp only [GenSf.ofGen, softX, List.count_nil, id] at this ⊢
  omega

/-- The soft steps at the constant invariant, over the goal stack (the count alone). -/
abbrev kgTrue (Γ : Type) : KUStepsGS (Γ := Γ) S Map (fun _ _ => True) :=
  KUStepsIS.toG (kuStepsIS_true (S := S) (Map := Map)) kuForkI_true

/-- **`+kerf` at every measure, its register out** (`kurs_kerfS` through `kerfS_sim`). -/
theorem kur_kerfReg {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) {P : Comp.Gen Map → Prop} (nex : NextL S)
    (hj : NoA nex.th) :
    kurT id (fun _ => True) P (sarR nex.laz) (kerf nex : CM Map (Nat × Nat)) (fun _ _ => True) (fun x => [x.2]) D :=
  kurT_ofSimS (kurs_kerfS (kuStepsIS_true (S := S) (Map := Map)) Dx (P := fun s => P s.g) nex hj) (kerfS_sim (le := false) nex)

/-- **`+collapse-lazy-atom` at every measure, with the label `+forl` joins at** (`KUStepsGS.collapseK` at the
constant invariant, through `collapseLazyAtomLS_lifts`). -/
theorem kur_collapseForl {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (nex : NextL S) :
    kurT id (fun _ => True) (fun g => LL nex.laz g) (sarR nex.laz) (collapseLazyAtomL nex : CM Map (Option (Nat × Nat)))
      (fun x g => ∀ p, x = some p → ForlAt p.2 nex.th g) (fun x => x.elim [] fun p => [p.1]) D :=
  kurT_ofSimS (le := false) ((kgTrue (S := S) (Map := Map) Unit).collapseK Dx nex [] () []) fun g =>
    collapseLazyAtomLS_lifts HoonMap.empty nex
      (fun r o => Compiler.lazyAll_of (fun o' _ => Or.inl (HoonMap.get_empty _)) o _) g

/-- `finS` simulates `finM` (the `%6` tail for `%pick`). -/
theorem finS_sim {le : Bool} (nexCond : NextL S) (lazy : Lazy S) :
    SimS (finS (Map := Map) nexCond lazy) (finM nexCond lazy) le := by
  unfold finS finM
  exact simS_withSoft (simS_ite _ (simS_liftS _) (simS_bind (simS_liftS _) fun o =>
    simS_bind (lazyShutS_sim _ _) fun _ => simS_liftS _))

/-- **The `%6` tail `finM` at every measure** (`kurs_finS` through `finS_sim`). -/
theorem kur_finM {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (St : KUSteps S Map D) (nexCond : NextL S)
    (lazy : Lazy S) (hj : NoA nexCond.th) :
    kurT id (fun _ => True) (fun g => LL nexCond.laz g ∧ LL lazy g) (sarR nexCond.laz ++ sarR lazy)
      (finM nexCond lazy : CM Map (NextL S)) (fun x g => LG x.goal g) (fun x => sarR x.laz) D :=
  kurT_ofSimS (kurs_finS Dx St (kgTrue (S := S) (Map := Map) Unit) nexCond lazy hj [] () []) (finS_sim (le := false) nexCond lazy)

/-! ## The direct call with `mono` `&` -/

/-- **`+mono-try-call`'s loop at every measure**: every register of the need is defined once (`%mov`
from the register taken apart), and so are the two fresh registers of each split (`%hed`, `%tal`). -/
theorem kur_monoTryLoopD {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (fail : Nat) :
    ∀ (ned : Need) (r o : Nat), kurT (Map := Map) id (fun _ => True) (fun _ => True) (flattenNeed ned)
      (monoTryLoop fail ned r o) (fun _ _ => True) (fun _ => []) D
  | Need.none, r, o => by
    unfold monoTryLoop; exact kur_pure (fun _ _ => trivial) fun y => by simp
  | Need.this rn, r, o => by
    unfold monoTryLoop
    exact kur_ite _ (fun _ _ _ _ e => by simp [crashM] at e)
      (Dx.emit _ _ [] fun y => by simp [blockDefs, aliasDst, flattenNeed])
  | Need.pair h t, r, o => by
    unfold monoTryLoop
    refine kur_bind (Dx.re' _) fun rt => kur_bind (Dx.re' _) fun rh => ?_
    refine kur_bind (kur_conseq (kur_frame (kur_monoTryLoopD Dx fail t rt o) (flattenNeed h ++ [rt, rh])
      (F := fun _ => True) fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
      (fun y => by simp only [flattenNeed, List.count_append, List.count_cons, List.count_nil]; omega)
      (fun _ _ => Nat.le_refl _)) fun ot => ?_
    refine kur_bind (kur_conseq (kur_frame (kur_monoTryLoopD Dx fail h rh ot) [rt, rh]
      (F := fun _ => True) fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
      (fun y => by simp only [List.count_append, List.nil_append]; omega)
      (fun _ _ => Nat.le_refl _)) fun oh => ?_
    refine kur_bind (Dx.emit _ ([] ++ [rt, rh]) [] fun y => by
      simp only [blockDefs, aliasDst, List.filterMap_cons, List.filterMap_nil, List.nil_append, List.count_cons,
        List.count_nil]; split <;> split <;> omega) fun os => ?_
    exact Dx.emit0 _ rfl []
  | Need.both rn h t, r, o => by
    unfold monoTryLoop
    refine kur_bind (Dx.re' _) fun rt => kur_bind (Dx.re' _) fun rh => ?_
    refine kur_bind (kur_conseq (kur_frame (kur_monoTryLoopD Dx fail t rt o) (flattenNeed h ++ [rt, rh, rn])
      (F := fun _ => True) fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
      (fun y => by simp only [flattenNeed, List.count_append, List.count_cons, List.count_nil]; omega)
      (fun _ _ => Nat.le_refl _)) fun ot => ?_
    refine kur_bind (kur_conseq (kur_frame (kur_monoTryLoopD Dx fail h rh ot) [rt, rh, rn]
      (F := fun _ => True) fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
      (fun y => by simp only [List.count_append, List.nil_append]; omega)
      (fun _ _ => Nat.le_refl _)) fun oh => ?_
    refine kur_ite _ (fun _ _ _ _ e => by simp [crashM] at e) ?_
    refine kur_bind (Dx.emit _ ([] ++ [rt, rh, rn]) [] fun y => by
      simp only [blockDefs, aliasDst, List.filterMap_cons, List.filterMap_nil, List.nil_append, List.count_cons,
        List.count_nil]; split <;> split <;> split <;> omega) fun os => ?_
    exact Dx.emit0 _ rfl []

/-- **The call blocks of `mono` `&` at every measure**: the goal's tree is consumed by `+kerf`, whose
register the merge block defines (`%mov`), the need's registers by `+mono-try-call`; the fresh register
`sub-pes` is out. -/
theorem kur_monoBlocksD {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (b : Bell) (key : Option Noun)
    (subNed : Need) (goal : CGoalL S) (hgj : GoalJ NoA goal) :
    kurT (Map := Map) id (fun _ => True) (LG goal) (sarG goal ++ flattenNeed subNed) (monoBlocks b key subNed goal)
      (fun _ _ => True) (fun x => [x.1]) D := by
  have triv : ∀ g g' : Comp.Gen Map, g.bo ≤ g'.bo → True → True := fun _ _ _ _ => trivial
  unfold monoBlocks
  rcases key with _ | k <;> cases goal
  rotate_left
  · refine kur_bind (Dx.re' _) fun subPes => ?_
    refine kur_bind (Dx.emit0 _ rfl _) fun opt => ?_
    refine kur_bind (Dx.emit0 _ rfl _) fun pes => ?_
    refine kur_bind (kur_conseq (kur_frame (kur_monoTryLoopD Dx pes subNed subPes opt) [subPes] (F := fun _ => True) triv)
      (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun y => by simp [sarG, List.count_append])
      (fun _ _ => Nat.le_refl _)) fun o => ?_
    exact kur_pure (fun _ _ => trivial) fun y => by simp
  all_goals
    refine kur_bind (kur_conseq (kur_frame (kur_postE (kur_simpleNextL Dx _) fun _ _ _ _ e =>
      simpleNextL_ends (goalJ_noA_iff.mp hgj) _ _ _ e) (flattenNeed subNed) (F := fun _ => True) triv)
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h.1) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun nex => ?_
    refine kur_preA fun hn => ?_
    refine kur_bind (kur_conseq (kur_frame (kur_kerfReg Dx (P := fun g => LG nex.goal g) nex hn) (flattenNeed subNed)
      (F := fun _ => True) triv) (fun _ h => ⟨h, trivial⟩) (fun _ _ _ => trivial) (fun _ => Nat.le_refl _)
      (fun _ _ => Nat.le_refl _)) fun a => ?_
    rcases a with ⟨out, pro⟩
    refine kur_bind (Dx.re' _) fun merged => kur_bind (Dx.re' _) fun subPes => ?_
    refine kur_bind (Dx.emit _ _ (flattenNeed subNed ++ [subPes]) fun y => by
      simp only [blockDefs, aliasDst, List.filterMap_cons, List.filterMap_nil, List.count_append, List.count_cons,
        List.count_nil, List.cons_append, List.nil_append]; omega) fun merge => ?_
    refine kur_bind (Dx.re' _) fun proOpt => kur_bind (Dx.re' _) fun proPes => ?_
    refine kur_bind (Dx.emit _ _ (flattenNeed subNed ++ [subPes] ++ [proPes]) fun y => by
      simp only [blockDefs, aliasDst_callOp, List.filterMap_cons, List.filterMap_nil, List.count_append,
        List.count_cons, List.count_nil, List.nil_append]; omega) fun opt => ?_
    refine kur_bind (Dx.emit _ _ (flattenNeed subNed ++ [subPes]) fun y => by
      simp only [blockDefs, aliasDst_callOp, List.filterMap_cons, List.filterMap_nil, List.count_append,
        List.count_cons, List.count_nil, List.nil_append]; omega) fun pes => ?_
    refine kur_bind (kur_conseq (kur_frame (kur_monoTryLoopD Dx pes subNed subPes opt) [subPes] (F := fun _ => True) triv)
      (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun y => Nat.le_refl _)
      (fun _ _ => Nat.le_refl _)) fun o => ?_
    exact kur_pure (fun _ _ => trivial) fun y => by simp

/-- **The direct call of `mono` `&` past `b-ned` at every measure** (`callPathDM`): the need on fresh
registers, the call blocks (`kur_monoBlocksD`), the formula's run or its skip, `+past`, the subject's run
toward `sub-pes`, `+copy`. -/
theorem kur_callPathDM {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (St : KUSteps S Map D) (env : CallEnv)
    {rp rq : CGoalL S → List Nat → CM Map (NextL S)} (p q : Nomm) (b : Bell) (key : Option Noun) (bNed : NeedOrd)
    (hp : kurR (Map := Map) id (fun _ => True) rp D NoA) (hq : kurR (Map := Map) id (fun _ => True) rq D NoA)
    (hpa : RunJ NoA rp) (hqa : RunJ NoA rq) (goal : CGoalL S) (hgj : GoalJ NoA goal) (region : List Nat) :
    kurT (Map := Map) id (fun _ => True) (LG goal) (sarG goal) (callPathDM env rp rq p q b key bNed goal region)
      (fun nex g => LG nex.goal g) (fun nex => sarR nex.laz) D := by
  unfold callPathDM
  refine kur_bind (kur_conseq (kur_frame (kus_needOrdAllocRegs Dx bNed) (sarG goal) (F := LG goal)
    (fun g g' k h => kum_lg_up h k)) (fun _ h => ⟨trivial, h⟩) (fun _ _ h => h.2) (fun y => by simp)
    (fun _ _ => Nat.le_refl _)) fun subNed => ?_
  refine kur_bind (kur_conseq (kur_monoBlocksD Dx b key subNed goal hgj) (fun _ h => h) (fun _ _ h => h)
    (fun y => by simp only [List.count_append]; omega) (fun _ _ => Nat.le_refl _)) fun a => ?_
  rcases a with ⟨subPes, callBlock⟩
  exact kur_conseq (kum_bin (R := []) kuLift_id St (gFam_const _) kuBinI_true noA_jmp0 env.cod p
    (fun R' => kurRG_const hp R' () []) hpa (ofSure (lazyReg subPes))
    (kum_fol (kurRG_const hq [] () []) hqa q (jmp0 callBlock) (noA_jmp0 _) region) region)
    (fun g _ => ⟨trivial, ll_ofSure _ _⟩) (fun _ _ h => h) (fun y => by rw [kur_sarR_reg]; simp)
    (fun _ _ => Nat.le_refl _)

#check @kurT_ofSimS
#check @kgTrue
#check @kur_kerfReg
#check @kur_collapseForl
#check @finS_sim
#check @kur_finM
#check @kur_monoTryLoopD
#check @kur_monoBlocksD
#check @kur_callPathDM

end Raw
end SkaModel
end Formalization
