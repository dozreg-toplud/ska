import lemmas.Ska.ArmWalkNeed

/-!
# One walk of the need loops for every step predicate with a post on what they return (track M27)

The walks of `Ska/ArmWalkNeed.lean` (`QuietSteps`) prove a closure predicate of the steps.  Three families ask of
`+add-ops` a fact of its ops (`NoSplit` for `KB`, `KSB` and `KPA`), which holds of the lists the need loops pass only
as an invariant of the walk: `+into-loop` grows its accumulator, `+copy-need-make-ops` returns its list, and the
literal lists of `+split-need`, `+crash-need` and `+mede` are conses.  So the predicate here carries a post on the
result, and the walks carry the fact of the ops along.

* `GoodSteps P G`: `P E α m R`, every run of `m` (writing at labels of `E`) returns a result meeting `R`; the laws
  `pure`, `bind`, `fail`, `re`, `+add-ops` of ops meeting `G` at a label of `E`, and `G` of `[]` and of the conses
  the need loops make (`%con`, `%mov`, `%imm`, `%cel`).  `ite`, `ofOpt`, `post_foldl` are derived.
* `gs_must`, `gs_splitNeed`, `gs_splitSure`, `gs_intoLoop` (from `G` of the accumulator), `gs_intoNeed`,
  `gs_intoSure`, `gs_copyNeed` (`G` of the returned list from `G` of the given one), `gs_lookPath`,
  `gs_sureRequireLook`, `gs_crashNeed`, `gs_medeLoop`, `gs_kernBoth`, `gs_kernLoop`, `gs_kernNeed`,
  `gs_needOrdAllocRegs`.

Instances: `kp_goodSteps` (`KB`, `Glue/GuardArms.lean`), `ks_goodSteps` (`KSB`, `Glue/SplitDefBase.lean`),
`kpa_goodSteps` (`KPA`, `Glue/GuardCallsD.lean`: `E` the labels `FL` at the base).  `+kern-need`'s list meets
`SDBody` only after `+kern-both` puts its `%mov` in front: that post stays a fact of the run (`kernNeed_sd`), joined to
the walk by `KS.and'`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **The laws the need loops need of a step predicate with a post, `P E α m R`** (`E`: the labels where `+add-ops`
may write; `R`: a post on the result), when `+add-ops` asks `G` of its ops: `G` of `[]` and of the conses the loops
make. -/
structure GoodSteps (P : (Nat → Prop) → (α : Type) → CM Map α → (α → Prop) → Prop) (G : List Pole → Prop) :
    Prop where
  pure : ∀ {α : Type} {E : Nat → Prop} {R : α → Prop} (a : α), R a → P E α (pure a) R
  bind : ∀ {α β : Type} {E : Nat → Prop} {m : CM Map α} {f : α → CM Map β} {Q : α → Prop} {R : β → Prop},
    P E α m Q → (∀ a, Q a → P E β (f a) R) → P E β (m >>= f) R
  fail : ∀ {α : Type} {E : Nat → Prop} {R : α → Prop}, P E α (fun _ => Option.none) R
  re : ∀ {E : Nat → Prop}, P E Nat re fun _ => True
  addOps : ∀ {E : Nat → Prop} {o : Nat} (ops : List Pole), G ops → E o → P E Unit (addOps o ops) fun _ => True
  nil : G []
  con : ∀ {h t d : Nat} {ops : List Pole}, G ops → G (Pole.con h t d :: ops)
  mov : ∀ {s d : Nat} {ops : List Pole}, G ops → G (Pole.mov s d :: ops)
  imm : ∀ {n : Noun} {d : Nat} {ops : List Pole}, G ops → G (Pole.imm n d :: ops)
  cel : ∀ {p : Nat} {ops : List Pole}, G ops → G (Pole.cel p :: ops)

/-- A `foldl` of steps that keep `P` at the post `R`. -/
theorem post_foldl {P : (Nat → Prop) → (α : Type) → CM Map α → (α → Prop) → Prop} {α β : Type}
    {E : Nat → Prop} {R : α → Prop} (f : CM Map α → β → CM Map α) (hf : ∀ acc b, P E α acc R → P E α (f acc b) R) :
    ∀ (l : List β) (acc : CM Map α), P E α acc R → P E α (l.foldl f acc) R
  | [], _, h => h
  | b :: l, acc, h => post_foldl f hf l (f acc b) (hf acc b h)

section Good
variable {P : (Nat → Prop) → (α : Type) → CM Map α → (α → Prop) → Prop} {G : List Pole → Prop}
  (C : GoodSteps P G)
include C

variable {E : Nat → Prop}

theorem GoodSteps.ite {α : Type} {R : α → Prop} (c : Prop) [Decidable c] {a b : CM Map α} (ha : P E α a R)
    (hb : P E α b R) : P E α (if c then a else b) R := by
  split
  · exact ha
  · exact hb

theorem GoodSteps.ofOpt {α : Type} (x : Option α) : P E α (liftO x) fun _ => True := by
  cases x with
  | none => exact C.fail
  | some a => exact C.pure a trivial

theorem GoodSteps.imms (n : Noun) (l : List Nat) : G (l.map fun x => Pole.imm n x) := by
  induction l with
  | nil => exact C.nil
  | cons _ l ih => exact C.imm ih

theorem gs_must (ned : Need) : P E (Nat × Need) (must ned) fun _ => True := by
  unfold must
  split
  · exact C.pure _ trivial
  · exact C.pure _ trivial
  · exact C.bind C.re fun _ _ => C.pure _ trivial
  · exact C.bind C.re fun _ _ => C.pure _ trivial

theorem gs_splitNeed {o : Nat} (ned : Need) (ho : E o) : P E (Need × Need) (splitNeed ned o) fun _ => True := by
  unfold splitNeed
  split
  · exact C.pure _ trivial
  · exact C.pure _ trivial
  · exact C.bind C.re fun _ _ => C.bind C.re fun _ _ =>
      C.bind (C.addOps _ (C.con C.nil) ho) fun _ _ => C.pure _ trivial
  · exact C.bind (gs_must C _) fun _ _ => C.bind (gs_must C _) fun _ _ =>
      C.bind (C.addOps _ (C.con C.nil) ho) fun _ _ => C.pure _ trivial

theorem gs_splitSure {o : Nat} (sur : Sure S) (ho : E o) : P E (Sure S × Sure S) (splitSure sur o) fun _ => True := by
  rw [splitSure_bind]
  exact C.bind (C.ofOpt _) fun _ _ => C.bind (gs_splitNeed C _ ho) fun _ _ => C.pure _ trivial

/-- **The loop of `+into-need`**, from `G` of its accumulator. -/
theorem gs_intoLoop {o : Nat} (ho : E o) : ∀ (axe : Nat) (ned : Need) (tack : List (Bool × Need)) (ops : List Pole),
    G ops → P E (Need × Need) (intoLoop o axe ned tack ops) fun _ => True := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    intro ned tack ops hops
    rw [intoLoop]
    split
    · exact C.bind (C.addOps _ hops ho) fun _ _ => C.pure _ trivial
    · have hl : mas axe < axe := mas_lt axe (by omega)
      split
      · exact ih _ hl _ _ _ hops
      · exact C.bind C.re fun _ _ => C.bind C.re fun _ _ => ih _ hl _ _ _ (C.con hops)
      · exact ih _ hl _ _ _ hops
      · exact C.bind (gs_must C _) fun _ _ => C.bind (gs_must C _) fun _ _ => ih _ hl _ _ _ (C.con hops)

theorem gs_intoNeed {o : Nat} (axe : Nat) (ned : Need) (ho : E o) :
    P E (Need × Need) (intoNeed axe ned o) fun _ => True := by
  unfold intoNeed
  exact C.ite _ C.fail (C.ite _ (C.pure _ trivial) (gs_intoLoop C ho _ _ _ _ C.nil))

theorem gs_intoSure {o : Nat} (axe : Nat) (sur : Sure S) (ho : E o) :
    P E (Sure S × Sure S) (intoSure axe sur o) fun _ => True := by
  rw [intoSure_bind]
  exact C.bind (C.ofOpt _) fun _ _ => C.bind (gs_intoNeed C _ _ ho) fun _ _ => C.pure _ trivial

/-- **`+copy-need-make-ops`**: its list meets `G` when the given one does (moves only). -/
theorem gs_copyNeed : ∀ (a b : Need) (ops : List Pole), G ops →
    P E (Need × List Pole) (copyNeed a b ops) fun x => G x.2
  | Need.none, _, _, h => by rw [copyNeed]; exact C.pure _ h
  | Need.this _, Need.none, _, h => by rw [copyNeed] <;> first | exact C.pure _ h | nofun
  | Need.pair _ _, Need.none, _, h => by rw [copyNeed] <;> first | exact C.pure _ h | nofun
  | Need.both _ _ _, Need.none, _, h => by rw [copyNeed] <;> first | exact C.pure _ h | nofun
  | Need.this _, Need.this _, _, h => by rw [copyNeed]; exact C.pure _ (C.mov h)
  | Need.this _, Need.both _ _ _, _, h => by rw [copyNeed]; exact C.pure _ (C.mov h)
  | Need.this _, Need.pair _ _, _, h => by rw [copyNeed]; exact C.bind C.re fun _ _ => C.pure _ (C.mov h)
  | Need.both _ _ _, Need.this _, _, h => by rw [copyNeed]; exact C.pure _ (C.mov h)
  | Need.pair _ _, Need.this _, _, h => by rw [copyNeed]; exact C.bind C.re fun _ _ => C.pure _ (C.mov h)
  | Need.both _ hl tl, Need.both _ hr tr, _, h => by
    rw [copyNeed]
    exact C.bind (gs_copyNeed hl hr _ (C.mov h)) fun _ hx => C.bind (gs_copyNeed tl tr _ hx) fun _ hy => C.pure _ hy
  | Need.both _ hl tl, Need.pair p q, _, h => by
    rw [copyNeed]
    exact C.bind C.re fun _ _ => C.bind (gs_copyNeed hl p _ (C.mov h)) fun _ hx =>
      C.bind (gs_copyNeed tl q _ hx) fun _ hy => C.pure _ hy
  | Need.pair pl ql, Need.pair pr qr, _, h => by
    rw [copyNeed]
    exact C.bind (gs_copyNeed pl pr _ h) fun _ hx => C.bind (gs_copyNeed ql qr _ hx) fun _ hy => C.pure _ hy
  | Need.pair pl ql, Need.both _ h' t, _, h => by
    rw [copyNeed]
    exact C.bind (gs_copyNeed pl h' _ h) fun _ hx => C.bind (gs_copyNeed ql t _ hx) fun _ hy => C.pure _ hy

theorem gs_lookPath : ∀ (axe : Nat) (ned : Need), P E Need (lookPath ned axe) fun _ => True := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    intro ned
    rw [lookPath.eq_def]
    split
    · split
      · exact C.bind C.re fun _ _ => C.pure _ trivial
      all_goals exact C.pure _ trivial
    · have hl : mas axe < axe := mas_lt axe (by omega)
      split <;> exact C.bind (ih _ hl _) fun _ _ => C.pure _ trivial

theorem gs_sureRequireLook (sur : Sure S) : P E Need (sureRequireLook sur) fun _ => True := by
  unfold sureRequireLook
  refine post_foldl _ (fun acc b h => C.bind h fun ned _ => ?_) _ _ (C.pure _ trivial)
  exact C.ite _ (C.pure _ trivial) (C.ite _ C.fail (gs_lookPath C _ _))

theorem gs_crashNeed {o : Nat} (atom : Sum Nat Nat) (ned : Need) (ho : E o) :
    P E Unit (crashNeed o atom ned) fun _ => True := by
  unfold crashNeed
  split
  · exact C.addOps _ (C.cel (C.imms _ _)) ho
  · exact C.bind C.re fun _ _ => C.addOps _ (C.imm (C.cel (C.imms _ _))) ho

theorem gs_medeLoop {o : Nat} (ho : E o) : ∀ (som : Noun) (ned : Need), P E Unit (medeLoop o som ned) fun _ => True
  | _, Need.none => by rw [medeLoop]; exact C.pure _ trivial
  | _, Need.this _ => by rw [medeLoop]; exact C.addOps _ (C.imm C.nil) ho
  | Noun.atom _, Need.pair _ _ => by rw [medeLoop]; exact gs_crashNeed C _ _ ho
  | Noun.cell a b, Need.pair p q => by rw [medeLoop]; exact C.bind (gs_medeLoop ho a p) fun _ _ => gs_medeLoop ho b q
  | Noun.atom _, Need.both _ _ _ => by rw [medeLoop]; exact gs_crashNeed C _ _ ho
  | Noun.cell a b, Need.both _ h t => by
    rw [medeLoop]
    exact C.bind (C.addOps _ (C.imm C.nil) ho) fun _ _ => C.bind (gs_medeLoop ho a h) fun _ _ => gs_medeLoop ho b t

theorem gs_kernBoth (r d : Nat) {kh kt : Nat → List Pole → CM Map (List Pole)}
    (hh : ∀ x a, P E (List Pole) (kh x a) fun _ => True) (ht : ∀ x a, P E (List Pole) (kt x a) fun _ => True)
    (ops : List Pole) : P E (List Pole) (kernBoth r d kh kt ops) fun _ => True := by
  unfold kernBoth
  exact C.bind C.re fun _ _ => C.bind (ht _ _) fun _ _ => C.bind C.re fun _ _ =>
    C.bind (hh _ _) fun _ _ => C.ite _ C.fail (C.pure _ trivial)

theorem gs_kernLoop : ∀ (r : Nat) (ned : Need) (ops : List Pole), P E (List Pole) (kernLoop r ned ops) fun _ => True
  | _, Need.none, _ => by unfold kernLoop; exact C.pure _ trivial
  | _, Need.this _, _ => by unfold kernLoop; exact C.ite _ C.fail (C.pure _ trivial)
  | _, Need.pair p q, _ => by
    unfold kernLoop
    exact C.bind C.re fun _ _ => gs_kernBoth C _ _ (fun x a => gs_kernLoop x p a) (fun x a => gs_kernLoop x q a) _
  | _, Need.both _ h t, _ => by
    unfold kernLoop
    exact gs_kernBoth C _ _ (fun x a => gs_kernLoop x h a) (fun x a => gs_kernLoop x t a) _

theorem gs_kernNeed (r : Nat) (ned : Need) : P E (List Pole) (kernNeed r ned) fun _ => True := gs_kernLoop C _ _ _

theorem gs_needOrdAllocRegs : ∀ (ord : NeedOrd), P E Need (needOrdAllocRegs ord) fun _ => True
  | NeedOrd.none => by rw [needOrdAllocRegs]; exact C.pure _ trivial
  | NeedOrd.this => by rw [needOrdAllocRegs]; exact C.bind C.re fun _ _ => C.pure _ trivial
  | NeedOrd.pair p q => by
    rw [needOrdAllocRegs]
    exact C.bind (gs_needOrdAllocRegs p) fun _ _ => C.bind (gs_needOrdAllocRegs q) fun _ _ =>
      C.ite _ C.fail (C.pure _ trivial)
  | NeedOrd.both p q => by
    rw [needOrdAllocRegs]
    exact C.bind C.re fun _ _ => C.bind (gs_needOrdAllocRegs p) fun _ _ =>
      C.bind (gs_needOrdAllocRegs q) fun _ _ => C.ite _ C.fail (C.pure _ trivial)

end Good

end Comp
end SkaModel
end Formalization
