import lemmas.Ska.ArmWalk
import lemmas.Ska.SccLoopSoft2
import lemmas.Ska.SccLoopSoftFin

/-!
# One walk of the soft loops of `+comp` for every step predicate closed under their steps (track M21)

The loops that read `soft.gen` run in `CMS` (`StateT GenSf Option`): `walkLazyS`, `kernS`, `lazyShutS`, `kerfS`,
`crashNeedS`, `medeLoopS`, `medeLS`, `collapseGateS`, `collapseLazyAtomLS`, and `+coerce-lazy`'s `sureNoneS`,
`sureLoopS`, `coerceLazyS`, `coerceLazyLS`.  They are made of `pure`, `bind`, a crash (`BindSteps` at `σ = GenSf`),
`get`, `withSoft`, `+soft-ask`, a soft entry's head, and lifted steps of `CM` (`SoftSteps`).  A predicate `P` on the
steps of `CMS` with those laws, whose lifted steps have a predicate `Q` with the laws of the need loops
(`QuietSteps`), holds of the soft loops, by ONE walk each.  The predicates of the soft run read no label, so `P` and
`Q` have none (`BindSteps fun _ => P`).  Instances: `QuietOn (·.g)` over `QM` (`Ska/RawStSoft.lean`,
`Ska/RawStFin.lean`), `KCS` over any step or `KC` (`Compiler/CompSccLoopSoftOk.lean`,
`Compiler/CompSccLoopSoftFinGate.lean`, and the tree walks of `Ska/SoftWalkNodes.lean`, `Ska/MeanRunFin.lean`,
`Ska/RunTotalSrc.lean`), `BKS` over `NC` (`Ska/BodyKeepRun.lean`), `BoUpS` over `BoUp` (`Ska/CollapseRun.lean`).

* `SoftSteps Q P`, `true_quietSteps`; `BindSteps.pure0`, `bind0`, `fail0`, `ite0` (the laws at no label).
* `SoftStepsG A Q P`, `SoftSteps.toG` (`A := True`); at it `as_crashNeedS`, `as_medeLoopSG`, `as_sureNoneS`,
  `as_sureLoopS`, whose asked need is their argument (track M31).
* `as_walkLazyS` / `as_walkForksS` / `as_walkBondsS`, `as_coerceLazyLS` / `as_coerceBondsS` / `as_coerceForksS`:
  a node step with `P` at every entry.
* `as_kernS`, `as_lazyShutS`, `as_kerfS`, `as_medeLoopS`, `as_medeLS`, `as_collapseGateS`, `as_collapseLazyAtomLS`,
  `as_coerceLazyS`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **The laws of a step predicate `P` on `CMS` that the soft loops need besides `BindSteps`**: `get`, the test of
`soft.gen` (`withSoft`), `+soft-ask`, the head of a soft entry, and a `liftS` of a step of `CM` that has `Q`. -/
structure SoftSteps (Q : (α : Type) → CM Map α → Prop) (P : (α : Type) → CMS Map α → Prop) : Prop where
  get : P (GenSf Map) get
  withSoft : ∀ {α : Type} {k : (Nat → Bool) → CMS Map α}, (∀ f, P α (k f)) → P α (withSoft k)
  ask : ∀ (o src : Nat) (ned : Need), P Unit (softAsk o src ned)
  head : ∀ (o : Nat), P Nat (softHead o)
  lift : ∀ {α : Type} {m : CM Map α}, Q α m → P α (liftS m)

/-- **`SoftSteps` with `+soft-ask` only at a need meeting `A`** (track M31). -/
structure SoftStepsG (A : Need → Prop) (Q : (α : Type) → CM Map α → Prop) (P : (α : Type) → CMS Map α → Prop) :
    Prop where
  get : P (GenSf Map) get
  withSoft : ∀ {α : Type} {k : (Nat → Bool) → CMS Map α}, (∀ f, P α (k f)) → P α (withSoft k)
  ask : ∀ (o src : Nat) (ned : Need), A ned → P Unit (softAsk o src ned)
  head : ∀ (o : Nat), P Nat (softHead o)
  lift : ∀ {α : Type} {m : CM Map α}, Q α m → P α (liftS m)

theorem SoftSteps.toG {Q : (α : Type) → CM Map α → Prop} {P : (α : Type) → CMS Map α → Prop} (D : SoftSteps Q P) :
    SoftStepsG (fun _ => True) Q P :=
  ⟨D.get, D.withSoft, fun o src ned _ => D.ask o src ned, D.head, D.lift⟩

/-- Every step has the laws of the need loops at the predicate `True`. -/
theorem true_quietSteps : QuietSteps (Map := Map) fun _ _ _ => True :=
  ⟨⟨fun _ => trivial, fun _ _ => trivial, trivial⟩, trivial, fun _ _ => trivial⟩

section Free
variable {σ : Type} {P : (α : Type) → StateT σ Option α → Prop} (C : BindSteps fun _ => P)
include C

theorem BindSteps.pure0 {α : Type} (a : α) : P α (Pure.pure a) := C.pure (E := fun _ => True) a

theorem BindSteps.bind0 {α β : Type} {m : StateT σ Option α} {f : α → StateT σ Option β} (hm : P α m)
    (hf : ∀ a, P β (f a)) : P β (m >>= f) := C.bind (E := fun _ => True) hm hf

theorem BindSteps.fail0 {α : Type} : P α (fun _ => Option.none) := C.fail (E := fun _ => True)

theorem BindSteps.ite0 {α : Type} (c : Prop) [Decidable c] {a b : StateT σ Option α} (ha : P α a) (hb : P α b) :
    P α (if c then a else b) := bs_ite (E := fun _ => True) C c ha hb

end Free

section Lazy
variable {P : (α : Type) → CMS Map α → Prop} (C : BindSteps (σ := GenSf Map) fun _ => P)
include C

mutual
/-- **`walkLazyS`**: a gate that has `P` at every entry. -/
theorem as_walkLazyS {f : Nat → Sure S → CMS Map Unit} : ∀ (o : Nat) (l : Lazy S),
    (∀ e ∈ (o, l) :: entries l, P Unit (f e.1 e.2.sure)) → P Unit (walkLazyS f o l)
  | o, mk s fk bd, hf => by
    rw [walkLazyS]
    refine C.bind0 (hf (o, mk s fk bd) List.mem_cons_self) fun _ => C.ite0 _ (C.pure0 _) ?_
    refine C.bind0 (as_walkForksS fk fun e he => hf e (List.mem_cons_of_mem _ ?_)) fun _ =>
      as_walkBondsS bd fun e he => hf e (List.mem_cons_of_mem _ ?_)
    all_goals (simp only [entries, List.mem_append]; first | exact Or.inl he | exact Or.inr he)

theorem as_walkForksS {f : Nat → Sure S → CMS Map Unit} : ∀ (l : List (ForkE S)),
    (∀ e ∈ forkEntries l, P Unit (f e.1 e.2.sure)) → P Unit (walkForksS f l)
  | [], _ => by rw [walkForksS]; exact C.pure0 _
  | ((oy, y), (on, n)) :: rest, h => by
    rw [walkForksS]
    refine C.bind0 (as_walkLazyS oy y fun e he => h e ?_) fun _ =>
      C.bind0 (as_walkLazyS on n fun e he => h e ?_) fun _ => as_walkForksS rest fun e he => h e ?_
    · rw [forkEntries]; exact List.mem_append_left _ (List.mem_append_left _ he)
    · rw [forkEntries]; exact List.mem_append_left _ (List.mem_append_right _ he)
    · rw [forkEntries]; exact List.mem_append_right _ he

theorem as_walkBondsS {f : Nat → Sure S → CMS Map Unit} : ∀ (l : List (Nat × Lazy S)),
    (∀ e ∈ bondEntries l, P Unit (f e.1 e.2.sure)) → P Unit (walkBondsS f l)
  | [], _ => by rw [walkBondsS]; exact C.pure0 _
  | (o, l) :: rest, h => by
    rw [walkBondsS]
    refine C.bind0 (as_walkLazyS o l fun e he => h e ?_) fun _ => as_walkBondsS rest fun e he => h e ?_
    · rw [bondEntries]; exact List.mem_append_left _ he
    · rw [bondEntries]; exact List.mem_append_right _ he
end

mutual
/-- **`+coerce-lazy`**: its node step has `P` at every entry (the node, then the bonds, then the forks). -/
theorem as_coerceLazyLS {ned : Need} {less : Cape} : ∀ (o : Nat) (l : Lazy S),
    (∀ e ∈ (o, l) :: entries l, P Unit (coerceLazyS ned e.1 e.2.sure less)) → P Unit (coerceLazyLS ned less o l)
  | o, mk s fk bd, hf => by
    rw [coerceLazyLS]
    refine C.bind0 (hf (o, mk s fk bd) List.mem_cons_self) fun _ => C.ite0 _ (C.pure0 _) ?_
    refine C.bind0 (as_coerceBondsS bd fun e he => hf e (List.mem_cons_of_mem _ ?_)) fun _ =>
      as_coerceForksS fk fun e he => hf e (List.mem_cons_of_mem _ ?_)
    all_goals (simp only [entries, List.mem_append]; first | exact Or.inl he | exact Or.inr he)

theorem as_coerceBondsS {ned : Need} {less : Cape} : ∀ (l : List (Nat × Lazy S)),
    (∀ e ∈ bondEntries l, P Unit (coerceLazyS ned e.1 e.2.sure less)) → P Unit (coerceBondsS ned less l)
  | [], _ => by rw [coerceBondsS]; exact C.pure0 _
  | (o, l) :: rest, h => by
    rw [coerceBondsS]
    refine C.bind0 (as_coerceLazyLS o l fun e he => h e ?_) fun _ => as_coerceBondsS rest fun e he => h e ?_
    · rw [bondEntries]; exact List.mem_append_left _ he
    · rw [bondEntries]; exact List.mem_append_right _ he

theorem as_coerceForksS {ned : Need} {less : Cape} : ∀ (l : List (ForkE S)),
    (∀ e ∈ forkEntries l, P Unit (coerceLazyS ned e.1 e.2.sure less)) → P Unit (coerceForksS ned less l)
  | [], _ => by rw [coerceForksS]; exact C.pure0 _
  | ((oy, y), (on, n)) :: rest, h => by
    rw [coerceForksS]
    refine C.bind0 (as_coerceLazyLS oy y fun e he => h e ?_) fun _ =>
      C.bind0 (as_coerceLazyLS on n fun e he => h e ?_) fun _ => as_coerceForksS rest fun e he => h e ?_
    · rw [forkEntries]; exact List.mem_append_left _ (List.mem_append_left _ he)
    · rw [forkEntries]; exact List.mem_append_left _ (List.mem_append_right _ he)
    · rw [forkEntries]; exact List.mem_append_right _ he
end

end Lazy

section Guarded
variable {A : Need → Prop} {Q : (α : Type) → CM Map α → Prop} {P : (α : Type) → CMS Map α → Prop}
  (C : BindSteps (σ := GenSf Map) fun _ => P) (D : SoftStepsG A Q P) (CQ : QuietSteps fun _ => Q)
  (hsub : ∀ N, A N → ∀ a b, (N = Need.pair a b ∨ ∃ r, N = Need.both r a b) → A a ∧ A b)
  (hpath : ∀ N a, A N → A (fromPath N a))
include C D CQ

/-- **`+crash-need`** with `+soft-ask`, at a need meeting `A`. -/
theorem as_crashNeedS (o : Nat) (atom : Sum Nat Nat) {ned : Need} (h : A ned) : P Unit (crashNeedS o atom ned) := by
  cases atom with
  | inr p =>
    rw [crashNeedS]
    exact D.withSoft fun _ => C.ite0 _ (D.ask _ _ _ h) (D.lift (qs_crashNeed (E := fun _ => True) CQ _ _ trivial))
  | inl n =>
    rw [crashNeedS]
    exact C.bind0 (D.lift (CQ.re (E := fun _ => True))) fun _ => D.withSoft fun _ =>
      C.ite0 _ (C.bind0 (D.head _) fun _ => C.bind0 (D.lift (CQ.addOps (E := fun _ => True) _ trivial)) fun _ =>
        D.ask _ _ _ h) (D.lift (CQ.addOps (E := fun _ => True) _ trivial))

include hsub in
/-- **The loop of `+mede`** with `crashNeedS`, at a need meeting `A` (`A` passes to the parts, `hsub`). -/
theorem as_medeLoopSG (o : Nat) : ∀ (som : Noun) (ned : Need), A ned → P Unit (medeLoopS o som ned)
  | _, Need.none, _ => by rw [medeLoopS]; exact C.pure0 _
  | _, Need.this _, _ => by rw [medeLoopS]; exact D.lift (CQ.addOps (E := fun _ => True) _ trivial)
  | Noun.atom _, Need.pair _ _, h => by rw [medeLoopS]; exact as_crashNeedS C D CQ _ _ h
  | Noun.cell a b, Need.pair p q, h => by
    rw [medeLoopS]; exact C.bind0 (as_medeLoopSG o a p (hsub _ h _ _ (.inl rfl)).1) fun _ =>
      as_medeLoopSG o b q (hsub _ h _ _ (.inl rfl)).2
  | Noun.atom _, Need.both _ _ _, h => by rw [medeLoopS]; exact as_crashNeedS C D CQ _ _ h
  | Noun.cell a b, Need.both r h t, hA => by
    rw [medeLoopS]
    exact C.bind0 (D.lift (CQ.addOps (E := fun _ => True) _ trivial)) fun _ =>
      C.bind0 (as_medeLoopSG o a h (hsub _ hA h t (Or.inr ⟨r, rfl⟩)).1) fun _ =>
        as_medeLoopSG o b t (hsub _ hA h t (Or.inr ⟨r, rfl⟩)).2

include hpath in
/-- `sureNone` with `+soft-ask`, at a target meeting `A` (`A` passes to `fromPath`, `hpath`). -/
theorem as_sureNoneS (o : Nat) (up : Option (Nat × Nat)) {tgt : Need} (ht : A tgt) : P Unit (sureNoneS o up tgt) := by
  unfold sureNoneS
  refine C.ite0 _ (C.pure0 _) ?_
  split
  · exact D.lift CQ.toBindSteps.fail0
  · exact D.withSoft fun _ => C.ite0 _ (D.ask _ _ _ (hpath _ _ ht)) (D.lift (CQ.toBindSteps.bind0
      (qs_kernNeed (E := fun _ => True) CQ _ _) fun _ => CQ.addOps (E := fun _ => True) _ trivial))

include hsub hpath in
/-- **`sure-loop` of `+coerce-lazy`** with `+soft-ask`, from a target meeting `A`. -/
theorem as_sureLoopS (o : Nat) : ∀ (up : Option (Nat × Nat)) (ned tgt : Need), A tgt → P Unit (sureLoopS o up ned tgt)
  | up, Need.none, tgt, ht => by simp only [sureLoopS]; exact as_sureNoneS C D CQ hpath o up ht
  | _, Need.this _, _, ht => by
    simp only [sureLoopS]
    exact D.withSoft fun _ => C.ite0 _ (D.ask _ _ _ ht) (D.lift (CQ.toBindSteps.bind0
      (qs_kernNeed (E := fun _ => True) CQ _ _) fun _ => CQ.addOps (E := fun _ => True) _ trivial))
  | up, Need.pair p q, tgt, ht => by
    cases tgt with
    | none => simp only [sureLoopS]; exact C.pure0 _
    | this _ => simp only [sureLoopS]; exact as_sureNoneS C D CQ hpath o up ht
    | pair tp tq => simp only [sureLoopS]; exact C.bind0 (as_sureLoopS o _ p tp (hsub _ ht _ _ (.inl rfl)).1) fun _ =>
        as_sureLoopS o _ q tq (hsub _ ht _ _ (.inl rfl)).2
    | both _ _ _ => simp only [sureLoopS]; exact as_sureNoneS C D CQ hpath o up ht
  | _, Need.both _ h t, tgt, ht => by
    cases tgt with
    | none => simp only [sureLoopS]; exact C.pure0 _
    | this _ =>
      simp only [sureLoopS]
      exact C.ite0 _ (D.lift CQ.toBindSteps.fail0) (D.lift (CQ.addOps (E := fun _ => True) _ trivial))
    | pair tp tq => simp only [sureLoopS]; exact C.bind0 (as_sureLoopS o _ h tp (hsub _ ht _ _ (.inl rfl)).1) fun _ =>
        as_sureLoopS o _ t tq (hsub _ ht _ _ (.inl rfl)).2
    | both d th tt =>
      have h2 := hsub _ ht th tt (Or.inr ⟨d, rfl⟩)
      simp only [sureLoopS]
      exact C.ite0 _ (D.lift CQ.toBindSteps.fail0) (C.bind0 (D.lift (CQ.addOps (E := fun _ => True) _ trivial))
        fun _ => C.bind0 (as_sureLoopS o _ h th h2.1) fun _ => as_sureLoopS o _ t tt h2.2)

end Guarded

section Arms
variable {Q : (α : Type) → CM Map α → Prop} {P : (α : Type) → CMS Map α → Prop}
  (C : BindSteps (σ := GenSf Map) fun _ => P) (D : SoftSteps Q P) (CQ : QuietSteps fun _ => Q)
include C D CQ

/-- **`+kern` with `+soft-ask`**. -/
theorem as_kernS (hp : ∀ r o, Q Nat (proxy r o)) (o : Nat) (laz : Lazy S) : P Nat (kernS o laz) := by
  unfold kernS
  refine C.bind0 (D.lift (CQ.re (E := fun _ => True))) fun r => C.bind0 D.get fun s => ?_
  refine C.ite0 _ (C.pure0 _) (C.bind0 (as_walkLazyS C o laz fun e _ => ?_) fun _ => C.pure0 _)
  refine C.bind0 (D.lift (qs_sureRequireLook (E := fun _ => True) CQ _)) fun ned => C.ite0 _ (C.pure0 _) ?_
  refine C.bind0 (C.ite0 _ (C.pure0 _) (D.lift (hp _ _))) fun src => D.withSoft fun sf => C.ite0 _ (D.ask _ _ _) ?_
  exact C.bind0 (D.lift (qs_kernNeed (E := fun _ => True) CQ _ _)) fun _ =>
    D.lift (CQ.addOps (E := fun _ => True) _ trivial)

/-- **`+lazy-shut`** with `+soft-less`. -/
theorem as_lazyShutS (hp : ∀ r o, Q Nat (proxy r o)) (o : Nat) (laz : Lazy S) : P (Lazy S) (lazyShutS o laz) := by
  unfold lazyShutS
  exact D.withSoft fun _ => C.ite0 _ (C.pure0 _) (C.bind0 (as_kernS C D CQ hp o laz) fun _ => C.pure0 _)

/-- **`+kerf`**: the hop to the goal (`hem`), then `kernS`. -/
theorem as_kerfS (hp : ∀ r o, Q Nat (proxy r o)) (nex : NextL S) (hem : Q Nat (emit ⟨[], [], Termin.hop nex.th⟩)) :
    P (Nat × Nat) (kerfS nex) := by
  unfold kerfS
  exact C.bind0 (D.lift hem) fun o => C.bind0 (as_kernS C D CQ hp o nex.laz) fun _ => C.pure0 _

/-- **The loop of `+mede`** with `crashNeedS` (`as_medeLoopSG` at `A := True`). -/
theorem as_medeLoopS (o : Nat) : ∀ (som : Noun) (ned : Need), P Unit (medeLoopS o som ned) :=
  fun som ned => as_medeLoopSG C D.toG CQ (fun _ _ _ _ _ => ⟨trivial, trivial⟩) o som ned trivial

/-- **`+mede`** reading `soft.gen`: the hop to the goal (`hem`), then the loop at every entry. -/
theorem as_medeLS (th : Jmp) (som : Noun) (laz : Lazy S) (hem : Q Nat (emit ⟨[], [], Termin.hop th⟩)) :
    P Nat (medeLS th som laz) := by
  unfold medeLS
  refine C.bind0 (D.lift hem) fun o => C.bind0 D.get fun _ => C.ite0 _ (C.pure0 _) ?_
  exact C.bind0 (as_walkLazyS C _ _ fun _ _ => C.bind0 (D.lift (qs_sureRequireLook (E := fun _ => True) CQ _))
    fun _ => as_medeLoopS C D CQ _ _ _) fun _ => C.pure0 _

/-- **The gate of `+collapse-lazy-atom`** with `crashNeedS`. -/
theorem as_collapseGateS (hp : ∀ r o, Q Nat (proxy r o)) (r o oLaz : Nat) (sur : Sure S) :
    P Unit (collapseGateS r o oLaz sur) := by
  unfold collapseGateS
  have hs : Q Nat (if oLaz = o then pure r else proxy r oLaz) :=
    CQ.toBindSteps.ite0 _ (CQ.toBindSteps.pure0 _) (hp _ _)
  refine C.bind0 (D.lift (qs_sureRequireLook (E := fun _ => True) CQ _)) fun ned => ?_
  split
  · exact C.pure0 _
  · exact C.ite0 _ (C.pure0 _) (D.lift (CQ.toBindSteps.bind0 hs fun _ => CQ.addOps (E := fun _ => True) _ trivial))
  · exact C.bind0 (D.lift hs) fun _ => as_crashNeedS C D.toG CQ _ _ trivial

/-- **`+collapse-lazy-atom`** reading `soft.gen`: its head (`hch`), then the gate at every entry. -/
theorem as_collapseLazyAtomLS (hp : ∀ r o, Q Nat (proxy r o))
    (hch : ∀ ned there, Q (Nat × Nat) (collapseHead ned there)) (nex : NextL S) :
    P (Option (Nat × Nat)) (collapseLazyAtomLS nex) := by
  unfold collapseLazyAtomLS
  refine C.ite0 _ C.fail0 (C.ite0 _ (C.pure0 _) ?_)
  refine C.bind0 (D.lift (qs_sureRequireLook (E := fun _ => True) CQ _)) fun _ =>
    C.bind0 (D.lift (hch _ _)) fun x => ?_
  rcases x with ⟨r, there⟩
  refine C.bind0 D.get fun _ => C.ite0 _ (C.pure0 _) ?_
  exact C.bind0 (as_walkLazyS C _ _ fun _ _ => as_collapseGateS C D CQ hp _ _ _ _) fun _ => C.pure0 _

/-- **One node of `+coerce-lazy`**: the looks, the target, `sure-loop`. -/
theorem as_coerceLazyS (ned : Need) (o : Nat) (laz : Sure S) (less : Cape) : P Unit (coerceLazyS ned o laz less) := by
  unfold coerceLazyS
  exact C.bind0 (D.lift (bs_liftO CQ.toBindSteps (E := fun _ => True) _)) fun _ =>
    C.bind0 (D.lift (qs_sureRequireLook (E := fun _ => True) CQ _)) fun _ =>
      as_sureLoopS C D.toG CQ (fun _ _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) o _ _ _ trivial

end Arms

end Comp
end SkaModel
end Formalization
