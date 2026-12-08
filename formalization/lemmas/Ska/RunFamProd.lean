import lemmas.Ska.RawInvCLKURunS

/-!
# The product of two goal-stack families (track W28n)

A goal-stack family `I : List (GEl S Γ) → σ → Prop` is run by the calculus of `RawInvCLKURun.lean`
through its laws (`GFam`) and its steps (`KUStepsGS`, field by field).  Two families run together as
their conjunction `AndI I1 I2`, the second's steps reading the first:
* **`gFam_and`**: the laws by conjunction; the ghost chosen by `enter` and `reset` is the first's, so the
  second must not read the top's ghost (`GBlind`).
* **`keepI_and`**: a field of the product from a field of each, where the second's field may read the
  first before the step (its pre is the product) and after it (its post is `ThenI`: the first's post
  implies the second's); **`keepI_rel`**: a field of the second that does not read the first.
* **`KUStepsIS.and`**: the steps that keep the stack (the state bundle), from each bundle.

`MeanRunProd.lean` builds `KUStepsGS` of `AndI DI MI` field by field from `DI`'s bundle and `MI`'s
fields through these (`MI`'s `split` reads `DI`'s `drop = false`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The product of two goal-stack families**: both hold at the stack and the state. -/
abbrev AndI {Γ σ : Type} (I1 I2 : List (GEl S Γ) → σ → Prop) (Gs : List (GEl S Γ)) (s : σ) : Prop :=
  I1 Gs s ∧ I2 Gs s

/-- **The second family after a step, given the first** (the post of a field of the second, which may
read the first's post). -/
abbrev ThenI {Γ σ : Type} (I1 I2 : List (GEl S Γ) → σ → Prop) (Gs : List (GEl S Γ)) (s : σ) : Prop :=
  I1 Gs s → I2 Gs s

/-- **A family that does not read the top element's ghost.** -/
def GBlind {Γ σ : Type} (I : List (GEl S Γ) → σ → Prop) : Prop :=
  ∀ {g : CGoalL S} {R : List (Lazy S)} {γ γ' : Γ} {Gs : List (GEl S Γ)} (s : σ), I ((g, R, γ) :: Gs) s →
    I ((g, R, γ') :: Gs) s

/-- **The laws of the product** by conjunction: `enter` and `reset` take the first's ghost, which the
second does not read at the top (`GBlind`).  Track C9x: at the first's frame predicate `Fr`; track C15: and frame law `Fl`;
track CU1: and top predicate `Tp`. -/
theorem gFam_and {Γ σ : Type} {I1 I2 : List (GEl S Γ) → σ → Prop} {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)}
    {Tp : Option (Γ → Prop)} (F1 : GFam I1 Fr Fl Tp)
    (F2 : GFam I2) (B2 : GBlind I2) : GFam (AndI I1 I2) Fr Fl Tp where
  perm {Gs Gs'} s hp := by
    have h1 := F1.perm s hp
    have h2 := F2.perm s hp
    cases Tp with
    | none => exact fun h => ⟨h1 h.1, h2 h.2⟩
    | some p => exact ⟨fun h => h1.1 h.1, fun t h => ⟨h1.2 t h.1, h2 h.2⟩⟩
  swap s h := ⟨F1.swap s h.1, F2.swap s h.2⟩
  shelve s h := ⟨F1.shelve s h.1, F2.shelve s h.2⟩
  dup0 s hG h := TpOff.imp2 And.intro (F1.dup0 s hG h.1) (F2.dup0 s hG h.2)
  enter s h := by
    obtain ⟨γ, h1⟩ := F1.enter s h.1
    obtain ⟨_, h2⟩ := F2.enter s h.2
    exact ⟨γ, h1.imp fun h1 => h1.imp fun h1 => ⟨h1, B2 s h2⟩⟩
  leave s h := ⟨F1.leave s (h.imp (FlAnd.imp And.left)), F2.leave s h.elim.elim.2⟩
  reset s h := by
    obtain ⟨γ, h1⟩ := F1.reset s h.1
    exact ⟨γ, h1, B2 s h.2⟩

/-- **A field of the product from a pre `J`** (track C11, U14 7.4): the first's post from `J`, and the second's
post given the first's.  At `J` the product, the FIRST family's field may read the second before the step (`CondFam`
reading `DI`'s jump bound in `AndI (CondFam ..) DI`, whose ghost is the first's, `gFam_and`). -/
theorem keepI_both {Γ σ α : Type} {π : σ → Comp.Gen Map} {I1 I2 : List (GEl S Γ) → σ → Prop} {J : σ → Prop}
    {F : α → List (GEl S Γ)} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {D : Comp.Gen Map → Nat → Nat}
    {X : σ → List Nat} (h1 : KeepI π J P ri m D X fun x => I1 (F x)) (h2 : KeepI π J P ri m D X fun x => ThenI I1 I2 (F x)) :
    KeepI π J P ri m D X fun x => AndI I1 I2 (F x) :=
  fun s x s' p e i gx => have j1 := h1 s x s' p e i gx; ⟨j1, h2 s x s' p e i gx j1⟩

/-- **A field of the product from a field of each**: the first's field, and the second's from the product
before the step to the second after it given the first after it (`keepI_both` at the product). -/
theorem keepI_and {Γ σ α : Type} {π : σ → Comp.Gen Map} {I1 I2 : List (GEl S Γ) → σ → Prop} {Gs : List (GEl S Γ)}
    {F : α → List (GEl S Γ)} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {D : Comp.Gen Map → Nat → Nat}
    {X : σ → List Nat} (h1 : KeepI π (I1 Gs) P ri m D X fun x => I1 (F x))
    (h2 : KeepI π (AndI I1 I2 Gs) P ri m D X fun x => ThenI I1 I2 (F x)) :
    KeepI π (AndI I1 I2 Gs) P ri m D X fun x => AndI I1 I2 (F x) :=
  keepI_both (fun s x s' p e i gx => h1 s x s' p e i.1 gx) h2

/-- **`keepI_and` with the first's pre from the product** (track CU7): the first's field may ask a pre `P'` that
the product before the step gives from the product's own pre (`+sect`'s `SqSel`: a state fact of the other factor). -/
theorem keepI_andPre {Γ σ α : Type} {π : σ → Comp.Gen Map} {I1 I2 : List (GEl S Γ) → σ → Prop} {Gs : List (GEl S Γ)}
    {F : α → List (GEl S Γ)} {P P' : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {D : Comp.Gen Map → Nat → Nat}
    {X : σ → List Nat} (h1 : KeepI π (I1 Gs) P' ri m D X fun x => I1 (F x))
    (hp : ∀ s, AndI I1 I2 Gs s → P s → P' s)
    (h2 : KeepI π (AndI I1 I2 Gs) P ri m D X fun x => ThenI I1 I2 (F x)) :
    KeepI π (AndI I1 I2 Gs) P ri m D X fun x => AndI I1 I2 (F x) :=
  keepI_both (fun s x s' p e i gx => h1 s x s' (hp s i p) e i.1 gx) h2

/-- **A field of the second that does not read the first.** -/
theorem keepI_rel {Γ σ α : Type} {π : σ → Comp.Gen Map} {I1 I2 : List (GEl S Γ) → σ → Prop} {Gs : List (GEl S Γ)}
    {F : α → List (GEl S Γ)} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {D : Comp.Gen Map → Nat → Nat}
    {X : σ → List Nat} (h : KeepI π (I2 Gs) P ri m D X fun x => I2 (F x)) :
    KeepI π (AndI I1 I2 Gs) P ri m D X fun x => ThenI I1 I2 (F x) :=
  fun s x s' p e i gx _ => h s x s' p e i.2 gx

/-- **Two fields of a second family that is itself a product** (track W28o): the field of its first part
(after the step given the outer first) and of its second part (given the outer first AND its first part
after the step). -/
theorem keepI_then {Γ σ α : Type} {π : σ → Comp.Gen Map} {I1 I2 I3 : List (GEl S Γ) → σ → Prop} {J : σ → Prop}
    {F : α → List (GEl S Γ)} {P : σ → Prop} {ri : List Nat} {m : StateT σ Option α} {D : Comp.Gen Map → Nat → Nat}
    {X : σ → List Nat} (h2 : KeepI π J P ri m D X fun x => ThenI I1 I2 (F x))
    (h3 : KeepI π J P ri m D X fun x => ThenI (AndI I1 I2) I3 (F x)) :
    KeepI π J P ri m D X fun x => ThenI I1 (AndI I2 I3) (F x) :=
  fun s x s' p e i gx d => have j := h2 s x s' p e i gx d; ⟨j, h3 s x s' p e i gx ⟨d, j⟩⟩

/-- **The state bundle of the product** (the steps that keep the stack), from each bundle (the second at
any potential; the product's potential is the first's).  Track C9s: at any switch `Nw`. -/
theorem KUStepsIS.and {I1 I2 : GenSf Map → Prop} {Rq Rq' : Map SoftCall → List Nat} {C : ∀ α : Type, CM Map α → Prop}
    {Sk : Prop} {Nw : Bool} (K1 : KUStepsIS S Map I1 Rq C Sk Nw) (K2 : KUStepsIS S Map I2 Rq' C Sk Nw) :
    KUStepsIS S Map (fun s => I1 s ∧ I2 s) Rq C Sk Nw where
  neutral hc hr s x s' p e i gx := ⟨K1.neutral hc hr s x s' p e i.1 gx, K2.neutral hc hr s x s' p e i.2 gx⟩
  forl sk r o s x s' p e i gx := ⟨K1.forl sk r o s x s' p e i.1 gx, K2.forl sk r o s x s' p e i.2 gx⟩
  ask sk s o src ned c hc i gx := ⟨K1.ask sk s o src ned c hc i.1 gx, K2.ask sk s o src ned c hc i.2 gx⟩
  new s o c hr hh i := ⟨K1.new s o c hr hh i.1, K2.new s o c hr hh i.2⟩
  move sk s call o h l c hc i := ⟨K1.move sk s call o h l c hc i.1, K2.move sk s call o h l c hc i.2⟩
  pot := K1.pot

#check @AndI
#check @ThenI
#check @GBlind
#check @gFam_and
#check @keepI_both
#print axioms keepI_both
#check @keepI_and
#check @keepI_andPre
#check @keepI_rel
#check @keepI_then
#check @KUStepsIS.and

end Raw
end SkaModel
end Formalization
