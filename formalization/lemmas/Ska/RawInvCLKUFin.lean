import lemmas.Ska.RawInvCLKURunS
import lemmas.Ska.SccLoopSoftFin

/-!
# The finish steps of the soft run as `kurT` (track O45)

`+coerce-lazy` with soft calls (`coerceLazyLS`, the step of `FinState` after `+need-ord-alloc-regs`)
as a soft `kurT` at every measure with `DAx` and every `KUStepsIS`: the registers of the tree
(`sarR`) are counted in, and none are counted out.  At a node, `+sure-require-look` hands the
node's registers to `sure-loop`; there `+kern-need` and `mov` define them (`kur_kernNeed`,
`kurs_addOps`), and `+soft-ask` drops them (`kurs_softAsk`).  O39 7.1's step "`+coerce-lazy` as a
soft `kurT`".

* `kurs_sureNoneS`, `kurs_sureLoopS`: `sure-loop` from the target's registers.
* `kurs_coerceLazyS`: one node, from its sure need's registers.
* `kurs_coerceLazyLS`, `kurs_coerceBondsS`, `kurs_coerceForksS`: the walk, from `sarR`.
-/

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {I : GenSf Map → Prop}
  {Rq : Map SoftCall → List Nat}

/-- A lifted crash has every triple. -/
theorem kurs_crashM {α : Type} {P : GenSf Map → Prop} {ri : List Nat} {Q : α → GenSf Map → Prop}
    {ro : α → List Nat} {D : Comp.Gen Map → Nat → Nat} :
    kurT GenSf.g I P ri (liftS (crashM : CM Map α)) Q ro D (softX Rq) :=
  fun _ _ _ _ e => by simp [liftS, crashM] at e

theorem liftO_blocks {α : Type} (x : Option α) :
    ∀ (g : Comp.Gen Map) a g', (liftO x : CM Map α) g = some (a, g') → g'.blocks = g.blocks := by
  intro g a g' e
  unfold liftO at e
  obtain ⟨b, -, e⟩ := Option.map_eq_some_iff.mp e
  cases e; rfl

/-- **A lifted `liftO`** keeps the state: its input registers pass through. -/
theorem kurs_liftO (Ki : KUStepsIS S Map I Rq) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D)
    {α : Type} {P : GenSf Map → Prop} (x : Option α) (ri : List Nat) :
    kurT GenSf.g I P ri (liftS (liftO x : CM Map α)) (fun _ _ => True) (fun _ => ri) D (softX Rq) :=
  kurs_rb (rbs_liftS kuLift_liftS Ki.toKUStepsI (NC.liftO' x) (Dx.rb (UpM.liftO' x) (liftO_blocks x) (KC.liftO' x)))
    fun _ _ => Nat.le_refl _

/-- **`+kern-need` then `+add-ops`, lifted**: the need's registers are defined. -/
theorem kurs_kernAdd (Ki : KUStepsIS S Map I Rq) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D)
    {P : GenSf Map → Prop} (o r : Nat) (n : Need) :
    kurT GenSf.g I P (flattenNeed n) (liftS (do let ops ← kernNeed r n; addOps o ops : CM Map Unit))
      (fun _ _ => True) (fun _ => []) D (softX Rq) :=
  kurs_ku kuLift_liftS Ki.toKUStepsI (NC.bind' (nc_kernLoop _ _ _) fun _ => NC.addOps' _ _)
    (kur_bind (kur_kernNeed Dx r n) fun ops => Dx.addOps o ops _ [] fun y => by simp)

/-- **The `%none` part of `sure-loop`**: the target's registers are counted in. -/
theorem kurs_sureNoneS (Ki : KUStepsIS S Map I Rq) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D)
    (o : Nat) (up : Option (Nat × Nat)) (tgt : Need) :
    kurT GenSf.g I (fun _ => True) (flattenNeed tgt) (sureNoneS o up tgt : CMS Map Unit) (fun _ _ => True)
      (fun _ => []) D (softX Rq) := by
  unfold sureNoneS
  refine kur_ite _ (kur_pure (fun _ _ => trivial) fun y => kur_cnt0 _ y) ?_
  rcases up with _ | ⟨r, a⟩
  · exact kurs_crashM
  · rw [← sar_fromPath tgt a]
    exact kurs_withSoft fun _ => kur_ite _ (kurs_softAsk Ki _ _ _) (kurs_kernAdd Ki Dx o r _)

/-- **`sure-loop` of `+coerce-lazy`** from the target's registers: every register of the target is
defined (`+kern-need`, `mov`) or asked of the soft call (`+soft-ask`). -/
theorem kurs_sureLoopS (Ki : KUStepsIS S Map I Rq) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (o : Nat) :
    ∀ (up : Option (Nat × Nat)) (ned tgt : Need),
      kurT GenSf.g I (fun _ => True) (flattenNeed tgt) (sureLoopS o up ned tgt : CMS Map Unit) (fun _ _ => True)
        (fun _ => []) D (softX Rq)
  | up, Need.none, tgt => by
    unfold sureLoopS
    exact kurs_sureNoneS Ki Dx o up tgt
  | _, Need.this r, tgt => by
    unfold sureLoopS
    exact kurs_withSoft fun _ => kur_ite _ (kurs_softAsk Ki _ _ _) (kurs_kernAdd Ki Dx o r _)
  | up, Need.pair p q, tgt => by
    unfold sureLoopS
    cases tgt with
    | pair tp tq =>
      exact kur_bind (kurs_frameC (kurs_sureLoopS Ki Dx o _ p tp) (X := flattenNeed tq)
        fun y => Nat.le_of_eq (by simp only [flattenNeed, List.count_append])) fun _ => kurs_sureLoopS Ki Dx o _ q tq
    | none => exact kur_pure (fun _ _ => trivial) fun y => kur_cnt0 _ y
    | this _ => exact kurs_sureNoneS Ki Dx o up _
    | both _ _ _ => exact kurs_sureNoneS Ki Dx o up _
  | _, Need.both r h t, tgt => by
    unfold sureLoopS
    cases tgt with
    | pair tp tq =>
      exact kur_bind (kurs_frameC (kurs_sureLoopS Ki Dx o _ h tp) (X := flattenNeed tq)
        fun y => Nat.le_of_eq (by simp only [flattenNeed, List.count_append])) fun _ => kurs_sureLoopS Ki Dx o _ t tq
    | both d th tt =>
      refine kur_ite _ kurs_crashM ?_
      refine kur_bind (kurs_addOps Ki Dx o [Pole.mov r d] (ro := flattenNeed th ++ flattenNeed tt) fun y => ?_)
        fun _ => ?_
      · rw [defsOf_mov]; simp only [flattenNeed, List.count_cons, List.count_append, List.count_nil]; omega
      exact kur_bind (kurs_frameC (kurs_sureLoopS Ki Dx o _ h th) (X := flattenNeed tt)
        fun y => Nat.le_of_eq (by simp only [List.count_append])) fun _ => kurs_sureLoopS Ki Dx o _ t tt
    | this d =>
      exact kur_ite _ kurs_crashM (kurs_addOps Ki Dx o _ (ro := []) fun y => by
        rw [defsOf_mov]; simp only [flattenNeed, List.count_nil, Nat.add_zero, Nat.le_refl])
    | none => exact kur_pure (fun _ _ => trivial) fun y => kur_cnt0 _ y

/-- **One node of `+coerce-lazy`** from its sure need's registers. -/
theorem kurs_coerceLazyS (Ki : KUStepsIS S Map I Rq) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D)
    (ned : Need) (less : Cape) (o : Nat) (s : Sure S) :
    kurT GenSf.g I (fun _ => True) (flattenNeed s.ned) (coerceLazyS ned o s less : CMS Map Unit) (fun _ _ => True)
      (fun _ => []) D (softX Rq) := by
  unfold coerceLazyS
  refine kur_bind (kurs_liftO Ki Dx (coerceLok s.lok less ned) (flattenNeed s.ned)) fun lok => ?_
  refine kur_bind (kurs_ku kuLift_liftS Ki.toKUStepsI (nc_sureRequireLook _) (Dx.srl ⟨s.ned, lok⟩)) fun tgt => ?_
  exact kurs_sureLoopS Ki Dx o _ ned tgt

mutual
/-- **`+coerce-lazy` with soft calls** (`coerceLazyLS`, the step of `FinState` after
`+need-ord-alloc-regs`) from the tree's registers `sarR`: none are counted out. -/
theorem kurs_coerceLazyLS (Ki : KUStepsIS S Map I Rq) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D)
    (ned : Need) (less : Cape) : ∀ (o : Nat) (l : Lazy S),
    kurT GenSf.g I (fun _ => True) (sarR l) (coerceLazyLS ned less o l : CMS Map Unit) (fun _ _ => True)
      (fun _ => []) D (softX Rq)
  | o, mk s f b => by
    unfold coerceLazyLS
    rw [sarR_mk]
    refine kur_bind (kurs_frameC (kurs_coerceLazyS Ki Dx ned less o s)
      (X := regsL (bondEntries b) ++ regsL (forkEntries f))
      fun y => Nat.le_of_eq (by simp only [List.count_append])) fun _ => ?_
    refine kur_ite _ (kur_pure (fun _ _ => trivial) fun y => kur_cnt0 _ y) ?_
    exact kur_bind (kurs_frameC (kurs_coerceBondsS Ki Dx ned less b) (X := regsL (forkEntries f))
      fun y => Nat.le_of_eq (by simp only [List.count_append])) fun _ => kurs_coerceForksS Ki Dx ned less f

theorem kurs_coerceBondsS (Ki : KUStepsIS S Map I Rq) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D)
    (ned : Need) (less : Cape) : ∀ (bd : List (Nat × Lazy S)),
    kurT GenSf.g I (fun _ => True) (regsL (bondEntries bd)) (coerceBondsS ned less bd : CMS Map Unit)
      (fun _ _ => True) (fun _ => []) D (softX Rq)
  | [] => by unfold coerceBondsS; exact kur_pure (fun _ _ => trivial) fun y => kur_cnt0 _ y
  | (o, l) :: rest => by
    unfold coerceBondsS
    rw [regsL_bond_cons]
    exact kur_bind (kurs_frameC (kurs_coerceLazyLS Ki Dx ned less o l) (X := regsL (bondEntries rest))
      fun z => Nat.le_of_eq (by simp only [List.count_append])) fun _ => kurs_coerceBondsS Ki Dx ned less rest

theorem kurs_coerceForksS (Ki : KUStepsIS S Map I Rq) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D)
    (ned : Need) (less : Cape) : ∀ (fk : List (ForkE S)),
    kurT GenSf.g I (fun _ => True) (regsL (forkEntries fk)) (coerceForksS ned less fk : CMS Map Unit)
      (fun _ _ => True) (fun _ => []) D (softX Rq)
  | [] => by unfold coerceForksS; exact kur_pure (fun _ _ => trivial) fun y => kur_cnt0 _ y
  | ((oy, y), (on, n)) :: rest => by
    unfold coerceForksS
    rw [regsL_fork_cons]
    refine kur_bind (kurs_frameC (kurs_coerceLazyLS Ki Dx ned less oy y) (X := sarR n ++ regsL (forkEntries rest))
      fun z => by simp only [List.count_append]; omega) fun _ => ?_
    exact kur_bind (kurs_frameC (kurs_coerceLazyLS Ki Dx ned less on n) (X := regsL (forkEntries rest))
      fun z => Nat.le_of_eq (by simp only [List.count_append])) fun _ => kurs_coerceForksS Ki Dx ned less rest
end

#check @kurs_crashM
#check @liftO_blocks
#check @kurs_liftO
#check @kurs_kernAdd
#check @kurs_sureNoneS
#check @kurs_sureLoopS
#check @kurs_coerceLazyS
#check @kurs_coerceLazyLS
#check @kurs_coerceBondsS
#check @kurs_coerceForksS
#print axioms kurs_coerceLazyLS

end Raw
end SkaModel
end Formalization
