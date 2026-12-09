import lemmas.Ska.CompLazyRun

/-!
# One walk of the need loops of `+comp` for every step predicate closed under their steps (track M16)

The need loops of `+comp` (`+must`, `+split-need`, `+split-sure`, the loop of `+into-need`, `+into-sure`,
`+copy-need-make-ops`, the loop of `+sure-require-look`, `+crash-need`, the loop of `+mede`, the loop of
`+kern-need`, `+need-ord-alloc-regs`) are made of five steps: `pure`, `bind`, a crash, `+re`, and `+add-ops` at
the block they fill.  A predicate `P E` on steps (`E`: the labels where a step may write) that holds of those
five holds of the loops, by ONE walk each.  Eight tracks walked them for their own predicate, line for line the
same (`QM`, `SimM`, `KC`, `KD`, `KT`, `KB`, `FB`, `KSB`; the census `open_composites.py` of track M16); six are
now instances (`QM`, `SimM`, `KC`, `KD`, `KT`, `FB`; `Ska/ArmWalk.lean` has the walks over lazy needs and the
arms).  `KB` (`Glue/GuardArms.lean`) and `KSB` (`Glue/SplitDefRun.lean`) ask of `+add-ops` a fact of its ops
(`NoSplit`, `SDBody`) that `QuietSteps.addOps` does not carry, so their need loops stay their own.

* `BindSteps P` (`pure`, `bind`, a crash; in `StateT σ Option` for any `σ`, so the soft loops in `CMS` use it too,
  `Ska/ArmWalkSoft.lean`, track M21) and `QuietSteps P`, which extends it with `+re` and `+add-ops`.
* `bs_ite`, `bs_liftO`, `bs_foldl`, `bs_foldlM`: `if`, `liftO`, the folds.
* `splitSure_bind`, `intoSure_bind`: `+split-sure` and `+into-sure` as binds.
* `qs_must`, `qs_splitNeed`, `qs_splitSure`, `qs_intoLoop`, `qs_intoNeed`, `qs_intoSure`, `qs_copyNeed`,
  `qs_lookPath`, `qs_sureRequireLook`, `qs_crashNeed`, `qs_medeLoop`, `qs_kernBoth`, `qs_kernLoop`,
  `qs_kernNeed`, `qs_needOrdAllocRegs`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **The laws of a step predicate `P E` that every walk needs**: `pure`, `bind` and a crash (`E`: the labels where
a step may write), in the monad `StateT σ Option` (`CM` at `σ = Gen`, `CMS` at `σ = GenSf`, track M21). -/
structure BindSteps {σ : Type} (P : (Nat → Prop) → (α : Type) → StateT σ Option α → Prop) : Prop where
  pure : ∀ {α : Type} {E : Nat → Prop} (a : α), P E α (pure a)
  bind : ∀ {α β : Type} {E : Nat → Prop} {m : StateT σ Option α} {f : α → StateT σ Option β}, P E α m →
    (∀ a, P E β (f a)) → P E β (m >>= f)
  fail : ∀ {α : Type} {E : Nat → Prop}, P E α (fun _ => Option.none)

/-- **The laws of a step predicate `P E` that the need loops need**: those of `BindSteps`, `+re`, and `+add-ops`
at a label of `E`. -/
structure QuietSteps (P : (Nat → Prop) → (α : Type) → CM Map α → Prop) : Prop extends BindSteps P where
  re : ∀ {E : Nat → Prop}, P E Nat re
  addOps : ∀ {E : Nat → Prop} {o : Nat} (ops : List Pole), E o → P E Unit (addOps o ops)

/-- `+split-sure` as a bind. -/
theorem splitSure_bind (sur : Sure S) (o : Nat) : (splitSure sur o : CM Map (Sure S × Sure S)) =
    (liftO (splitLok sur.lok) >>= fun l => splitNeed sur.ned o >>= fun n =>
      pure ((⟨n.1, l.1⟩, ⟨n.2, l.2⟩) : Sure S × Sure S)) := by
  funext g
  unfold splitSure liftO
  rw [bind_apply]
  cases splitLok sur.lok with
  | none => rfl
  | some l =>
    show _ = (splitNeed sur.ned o g).bind _
    cases splitNeed sur.ned o g <;> rfl

/-- `+into-sure` as a bind. -/
theorem intoSure_bind (axe : Nat) (sur : Sure S) (o : Nat) : (intoSure axe sur o : CM Map (Sure S × Sure S)) =
    (liftO (intoLok axe sur.lok) >>= fun l => intoNeed axe sur.ned o >>= fun n =>
      pure ((⟨n.1, l.1⟩, ⟨n.2, if axe = 1 then l.2 else HoonSet.put l.2 axe⟩) : Sure S × Sure S)) := by
  funext g
  unfold intoSure liftO
  rw [bind_apply]
  cases intoLok axe sur.lok with
  | none => rfl
  | some l =>
    show _ = (intoNeed axe sur.ned o g).bind _
    cases intoNeed axe sur.ned o g <;> rfl

section Bind
variable {σ : Type} {P : (Nat → Prop) → (α : Type) → StateT σ Option α → Prop} (C : BindSteps P)
include C

theorem bs_ite {α : Type} {E : Nat → Prop} (c : Prop) [Decidable c] {a b : StateT σ Option α} (ha : P E α a)
    (hb : P E α b) : P E α (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- A `foldl` of steps that keep `P`. -/
theorem bs_foldl {α β : Type} {E : Nat → Prop} (f : StateT σ Option α → β → StateT σ Option α)
    (hf : ∀ acc b, P E α acc → P E α (f acc b)) :
    ∀ (l : List β) (acc : StateT σ Option α), P E α acc → P E α (l.foldl f acc)
  | [], _, h => h
  | b :: l, acc, h => bs_foldl f hf l (f acc b) (hf acc b h)

/-- A `foldlM` of steps that keep `P`. -/
theorem bs_foldlM {α β : Type} {E : Nat → Prop} {f : α → β → StateT σ Option α} (hf : ∀ a b, P E α (f a b)) :
    ∀ (l : List β) (a : α), P E α (l.foldlM f a : StateT σ Option α)
  | [], a => by rw [List.foldlM_nil]; exact C.pure a
  | b :: l, a => by rw [List.foldlM_cons]; exact C.bind (hf a b) fun a' => bs_foldlM hf l a'

end Bind

theorem bs_liftO {P : (Nat → Prop) → (α : Type) → CM Map α → Prop} (C : BindSteps P) {α : Type} {E : Nat → Prop}
    (x : Option α) : P E α (liftO x) := by
  cases x with
  | none => exact C.fail
  | some a => exact C.pure a

section Quiet
variable {P : (Nat → Prop) → (α : Type) → CM Map α → Prop} (C : QuietSteps P)
include C

variable {E : Nat → Prop}

theorem qs_must (ned : Need) : P E (Nat × Need) (must ned) := by
  unfold must
  split
  · exact C.pure _
  · exact C.pure _
  · exact C.bind C.re fun _ => C.pure _
  · exact C.bind C.re fun _ => C.pure _

theorem qs_splitNeed {o : Nat} (ned : Need) (ho : E o) : P E (Need × Need) (splitNeed ned o) := by
  unfold splitNeed
  split
  · exact C.pure _
  · exact C.pure _
  · exact C.bind C.re fun _ => C.bind C.re fun _ => C.bind (C.addOps _ ho) fun _ => C.pure _
  · exact C.bind (qs_must C _) fun _ => C.bind (qs_must C _) fun _ => C.bind (C.addOps _ ho) fun _ => C.pure _

theorem qs_splitSure {o : Nat} (sur : Sure S) (ho : E o) : P E (Sure S × Sure S) (splitSure sur o) := by
  rw [splitSure_bind]
  exact C.bind (bs_liftO C.toBindSteps _) fun _ => C.bind (qs_splitNeed C _ ho) fun _ => C.pure _

theorem qs_intoLoop {o : Nat} (ho : E o) : ∀ (axe : Nat) (ned : Need) (tack : List (Bool × Need)) (ops : List Pole),
    P E (Need × Need) (intoLoop o axe ned tack ops) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    intro ned tack ops
    rw [intoLoop]
    split
    · exact C.bind (C.addOps _ ho) fun _ => C.pure _
    · have hl : mas axe < axe := mas_lt axe (by omega)
      split
      · exact ih _ hl _ _ _
      · exact C.bind C.re fun _ => C.bind C.re fun _ => ih _ hl _ _ _
      · exact ih _ hl _ _ _
      · exact C.bind (qs_must C _) fun _ => C.bind (qs_must C _) fun _ => ih _ hl _ _ _

theorem qs_intoNeed {o : Nat} (axe : Nat) (ned : Need) (ho : E o) : P E (Need × Need) (intoNeed axe ned o) := by
  unfold intoNeed
  exact bs_ite C.toBindSteps _ C.fail (bs_ite C.toBindSteps _ (C.pure _) (qs_intoLoop C ho _ _ _ _))

theorem qs_intoSure {o : Nat} (axe : Nat) (sur : Sure S) (ho : E o) : P E (Sure S × Sure S) (intoSure axe sur o) := by
  rw [intoSure_bind]
  exact C.bind (bs_liftO C.toBindSteps _) fun _ => C.bind (qs_intoNeed C _ _ ho) fun _ => C.pure _

theorem qs_copyNeed : ∀ (a b : Need) (ops : List Pole), P E (Need × List Pole) (copyNeed a b ops)
  | Need.none, _, _ => by rw [copyNeed]; exact C.pure _
  | Need.this _, Need.none, _ => by rw [copyNeed] <;> first | exact C.pure _ | nofun
  | Need.pair _ _, Need.none, _ => by rw [copyNeed] <;> first | exact C.pure _ | nofun
  | Need.both _ _ _, Need.none, _ => by rw [copyNeed] <;> first | exact C.pure _ | nofun
  | Need.this _, Need.this _, _ => by rw [copyNeed]; exact C.pure _
  | Need.this _, Need.both _ _ _, _ => by rw [copyNeed]; exact C.pure _
  | Need.this _, Need.pair _ _, _ => by rw [copyNeed]; exact C.bind C.re fun _ => C.pure _
  | Need.both _ _ _, Need.this _, _ => by rw [copyNeed]; exact C.pure _
  | Need.pair _ _, Need.this _, _ => by rw [copyNeed]; exact C.bind C.re fun _ => C.pure _
  | Need.both _ hl tl, Need.both _ hr tr, _ => by
    rw [copyNeed]
    exact C.bind (qs_copyNeed hl hr _) fun _ => C.bind (qs_copyNeed tl tr _) fun _ => C.pure _
  | Need.both _ hl tl, Need.pair p q, _ => by
    rw [copyNeed]
    exact C.bind C.re fun _ => C.bind (qs_copyNeed hl p _) fun _ => C.bind (qs_copyNeed tl q _) fun _ => C.pure _
  | Need.pair pl ql, Need.pair pr qr, _ => by
    rw [copyNeed]
    exact C.bind (qs_copyNeed pl pr _) fun _ => C.bind (qs_copyNeed ql qr _) fun _ => C.pure _
  | Need.pair pl ql, Need.both _ h t, _ => by
    rw [copyNeed]
    exact C.bind (qs_copyNeed pl h _) fun _ => C.bind (qs_copyNeed ql t _) fun _ => C.pure _

theorem qs_lookPath : ∀ (axe : Nat) (ned : Need), P E Need (lookPath ned axe) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    intro ned
    rw [lookPath.eq_def]
    split
    · split
      · exact C.bind C.re fun _ => C.pure _
      · exact C.pure _
      · exact C.pure _
      · exact C.pure _
    · have hl : mas axe < axe := mas_lt axe (by omega)
      split
      · exact C.bind (ih _ hl _) fun _ => C.pure _
      · exact C.bind (ih _ hl _) fun _ => C.pure _

theorem qs_sureRequireLook (sur : Sure S) : P E Need (sureRequireLook sur) := by
  unfold sureRequireLook
  refine bs_foldl C.toBindSteps _ (fun acc b h => C.bind h fun ned => ?_) _ _ (C.pure _)
  exact bs_ite C.toBindSteps _ (C.pure _) (bs_ite C.toBindSteps _ C.fail (qs_lookPath C _ _))

theorem qs_crashNeed {o : Nat} (atom : Sum Nat Nat) (ned : Need) (ho : E o) : P E Unit (crashNeed o atom ned) := by
  unfold crashNeed
  split
  · exact C.addOps _ ho
  · exact C.bind C.re fun _ => C.addOps _ ho

theorem qs_medeLoop {o : Nat} (ho : E o) : ∀ (som : Noun) (ned : Need), P E Unit (medeLoop o som ned)
  | _, Need.none => by rw [medeLoop]; exact C.pure _
  | _, Need.this _ => by rw [medeLoop]; exact C.addOps _ ho
  | Noun.atom _, Need.pair _ _ => by rw [medeLoop]; exact qs_crashNeed C _ _ ho
  | Noun.cell a b, Need.pair p q => by
    rw [medeLoop]; exact C.bind (qs_medeLoop ho a p) fun _ => qs_medeLoop ho b q
  | Noun.atom _, Need.both _ _ _ => by rw [medeLoop]; exact qs_crashNeed C _ _ ho
  | Noun.cell a b, Need.both _ h t => by
    rw [medeLoop]
    exact C.bind (C.addOps _ ho) fun _ => C.bind (qs_medeLoop ho a h) fun _ => qs_medeLoop ho b t

theorem qs_kernBoth (r d : Nat) {kh kt : Nat → List Pole → CM Map (List Pole)}
    (hh : ∀ x a, P E (List Pole) (kh x a)) (ht : ∀ x a, P E (List Pole) (kt x a)) (ops : List Pole) :
    P E (List Pole) (kernBoth r d kh kt ops) := by
  unfold kernBoth
  exact C.bind C.re fun _ => C.bind (ht _ _) fun _ => C.bind C.re fun _ =>
    C.bind (hh _ _) fun _ => bs_ite C.toBindSteps _ C.fail (C.pure _)

theorem qs_kernLoop : ∀ (r : Nat) (ned : Need) (ops : List Pole), P E (List Pole) (kernLoop r ned ops)
  | _, Need.none, _ => by unfold kernLoop; exact C.pure _
  | _, Need.this _, _ => by unfold kernLoop; exact bs_ite C.toBindSteps _ C.fail (C.pure _)
  | _, Need.pair p q, _ => by
    unfold kernLoop
    exact C.bind C.re fun _ =>
      qs_kernBoth C _ _ (fun x a => qs_kernLoop x p a) (fun x a => qs_kernLoop x q a) _
  | _, Need.both _ h t, _ => by
    unfold kernLoop
    exact qs_kernBoth C _ _ (fun x a => qs_kernLoop x h a) (fun x a => qs_kernLoop x t a) _

theorem qs_kernNeed (r : Nat) (ned : Need) : P E (List Pole) (kernNeed r ned) := qs_kernLoop C _ _ _

theorem qs_needOrdAllocRegs : ∀ (ord : NeedOrd), P E Need (needOrdAllocRegs ord)
  | NeedOrd.none => by rw [needOrdAllocRegs]; exact C.pure _
  | NeedOrd.this => by rw [needOrdAllocRegs]; exact C.bind C.re fun _ => C.pure _
  | NeedOrd.pair p q => by
    rw [needOrdAllocRegs]
    exact C.bind (qs_needOrdAllocRegs p) fun _ => C.bind (qs_needOrdAllocRegs q) fun _ =>
      bs_ite C.toBindSteps _ C.fail (C.pure _)
  | NeedOrd.both p q => by
    rw [needOrdAllocRegs]
    exact C.bind C.re fun _ => C.bind (qs_needOrdAllocRegs p) fun _ => C.bind (qs_needOrdAllocRegs q) fun _ =>
      bs_ite C.toBindSteps _ C.fail (C.pure _)

end Quiet

end Comp
end SkaModel
end Formalization
