import lemmas.Ska.CompLazyRun
import lemmas.Ska.CompNestCoerce

/-!
# One walk of `+fork`'s loops for every step predicate closed under their steps (track M12)

`+fork` (`forkL`), its loops `forkLoop`, `forkForks`, `forkBonds`, `+fork-sure`, `+fork-need` and the loop of
`+fork-need` are made of a few steps: `+oo`, `+re`, `+copy-tag`, `+proxy`, the `+emit` of a join and of a `%brz`
block, the `+emir` of a kid's hop, and `+insert-hop`.  A predicate `P E` on steps (`E`: the labels where a step may
write) that binds and holds of those steps holds of the loops, by ONE walk.  Five tracks walked the loops for their
own predicate, line for line the same (track M7, `pairs-fork-kerf.txt`); each is now an instance:

* `NeedSteps P Q`, `ForkSteps P Q T`: the laws, of `+fork-need` and of the loops.  `Q` is a clause on the need of a
  node (the parameters of its join), `T` a clause on a tree that hands `Q` to the root's need and `T` to the
  subtrees.
* `fb_entries_mk`, `fb_entries_fork`, `fb_entries_bond`: the entries of a node, a fork, a bond (moved here from
  `Ska/RunTotalBody.lean`).
* `fw_forkNeedGo`, `fw_forkNeed`, `fw_forkSure`; `fw_forkLoop`, `fw_forkForks`, `fw_forkBonds` (one mutual
  induction); `fw_forkL`.

The instances: `BK` (`bk_forkSteps`, `Ska/BodyKeepStep.lean`), `FB` (`fb_forkSteps`, `Ska/RunTotalBody.lean`),
`BTrip` (`bt_forkSteps`, `Ska/TotInvGen.lean`), `KSB` (`ks_forkSteps`, `Glue/SplitDefRun.lean`), `KM`
(`km_forkSteps`, `Compiler/CompForkKeep.lean`).  Four more walked `+fork-sure` alone: `KD`, `KT`, `KC`, `KB`
(`kd_needSteps`, `kt_needSteps`, `kc_needSteps`, `kp_needSteps`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **The laws of a step predicate `P E` that `+fork-need` and `+fork-sure` need** (`E`: the labels where the step
may write; a kid's `+emir` writes at a label of `E`).  `Q`: a clause on the need whose registers are a join's
parameters. -/
structure NeedSteps (P : (Nat → Prop) → (α : Type) → CM Map α → Prop) (Q : Need → Prop) : Prop where
  pure : ∀ {α : Type} {E : Nat → Prop} (a : α), P E α (pure a)
  bind : ∀ {α β : Type} {E : Nat → Prop} {m : CM Map α} {f : α → CM Map β}, P E α m → (∀ a, P E β (f a)) →
    P E β (m >>= f)
  re : ∀ {E : Nat → Prop}, P E Nat re
  join : ∀ {E : Nat → Prop} {ned : Need} (o : Nat), Q ned → P E Nat (emit ⟨flattenNeed ned, [], Termin.hop (jmp0 o)⟩)
  kid : ∀ {E : Nat → Prop} {o : Nat} (l : List Nat) (b : Nat), E o →
    P E Unit (emir o ⟨[], [], Termin.hop ⟨l.map some, b⟩⟩)

/-- **The laws of a step predicate `P E` that `+fork`'s loops need**: those of `NeedSteps`, and `+oo` hands its
label to the rest, `+copy-tag` and `+insert-hop` write at labels of `E`.  `T`: a clause on a tree, giving `Q` at its
root's need and `T` at its subtrees. -/
structure ForkSteps (P : (Nat → Prop) → (α : Type) → CM Map α → Prop) (Q : Need → Prop) (T : Lazy S → Prop) :
    Prop extends NeedSteps P Q where
  mono : ∀ {α : Type} {E E' : Nat → Prop} {m : CM Map α}, P E α m → (∀ x, E x → E' x) → P E' α m
  ooF : ∀ {β : Type} {E : Nat → Prop} {f : Nat → CM Map β}, (∀ o, P (fun y => E y ∨ y = o) β (f o)) →
    P E β (oo >>= f)
  fail : ∀ {α : Type} {E : Nat → Prop}, P E α (fun _ => Option.none)
  copyTag : ∀ {E : Nat → Prop} {tos : List Nat} (frm : Nat), (∀ t ∈ tos, E t) → P E Unit (copyTag frm tos)
  proxy : ∀ {E : Nat → Prop} (r o : Nat), P E Nat (proxy r o)
  brz : ∀ {E : Nat → Prop} (p : Nat) (j0 j1 : Jmp), P E Nat (emit ⟨[], [], Termin.brz p j0 j1⟩)
  insertHop : ∀ {E : Nat → Prop} {a o2 : Nat} (o1 : Nat), E a → E o2 → P E Unit (insertHop a o1 o2)
  tree : ∀ {s : Sure S} {fk : List (ForkE S)} {bd : List (Nat × Lazy S)}, T (mk s fk bd) →
    Q s.ned ∧ (∀ e ∈ fk, T e.1.2 ∧ T e.2.2) ∧ ∀ e ∈ bd, T e.2

/-! ## The entries of a node, a fork, a bond -/

theorem fb_entries_mk {E : Nat → Prop} {s : Sure S} {f : List (ForkE S)} {b : List (Nat × Lazy S)}
    (he : ∀ e ∈ entries (mk s f b), E e.1) :
    (∀ e ∈ forkEntries f, E e.1) ∧ ∀ e ∈ bondEntries b, E e.1 :=
  ⟨fun e h => he e (by simp only [entries, List.mem_append]; exact Or.inr h),
    fun e h => he e (by simp only [entries, List.mem_append]; exact Or.inl h)⟩

theorem fb_entries_fork {E : Nat → Prop} {oy on : Nat} {y n : Lazy S} {rest : List (ForkE S)}
    (h : ∀ e ∈ forkEntries (((oy, y), (on, n)) :: rest), E e.1) :
    (E oy ∧ ∀ e ∈ entries y, E e.1) ∧ (E on ∧ ∀ e ∈ entries n, E e.1) ∧ ∀ e ∈ forkEntries rest, E e.1 :=
  ⟨⟨h (oy, y) (by simp [forkEntries]), fun e he => h e (by simp [forkEntries, he])⟩,
    ⟨h (on, n) (by simp [forkEntries]), fun e he => h e (by simp [forkEntries, he])⟩,
    fun e he => h e (by simp [forkEntries, he])⟩

theorem fb_entries_bond {E : Nat → Prop} {o : Nat} {l : Lazy S} {rest : List (Nat × Lazy S)}
    (h : ∀ e ∈ bondEntries ((o, l) :: rest), E e.1) :
    (E o ∧ ∀ e ∈ entries l, E e.1) ∧ ∀ e ∈ bondEntries rest, E e.1 :=
  ⟨⟨h (o, l) (by simp [bondEntries]), fun e he => h e (by simp [bondEntries, he])⟩,
    fun e he => h e (by simp [bondEntries, he])⟩

/-! ## The walk -/

section Need
variable {P : (Nat → Prop) → (α : Type) → CM Map α → Prop} {Q : Need → Prop} (C : NeedSteps P Q)
include C

/-- The loop of `+fork-need`: fresh registers only. -/
theorem fw_forkNeedGo {E : Nat → Prop} : ∀ (ned : Need), P E (Need × Need) (forkNeedGo ned)
  | Need.none => by rw [forkNeedGo]; exact C.pure _
  | Need.this _ => by rw [forkNeedGo]; exact C.bind C.re fun _ => C.bind C.re fun _ => C.pure _
  | Need.pair p q => by
    rw [forkNeedGo]
    refine C.bind (fw_forkNeedGo p) fun x => ?_
    rcases x with ⟨h0, h1⟩
    refine C.bind (fw_forkNeedGo q) fun y => ?_
    rcases y with ⟨t0, t1⟩
    exact C.pure _
  | Need.both _ h t => by
    rw [forkNeedGo]
    refine C.bind C.re fun _ => C.bind C.re fun _ => C.bind (fw_forkNeedGo h) fun x => ?_
    rcases x with ⟨h0, h1⟩
    refine C.bind (fw_forkNeedGo t) fun y => ?_
    rcases y with ⟨t0, t1⟩
    exact C.pure _

/-- `+fork-need`: a fresh join and the two kids `o0`, `o1`. -/
theorem fw_forkNeed {E : Nat → Prop} {o o0 o1 : Nat} (ned : Need) (hQ : Q ned) (h0 : E o0) (h1 : E o1) :
    P E (Need × Need) (forkNeed ned o o0 o1) := by
  unfold forkNeed
  refine C.bind (fw_forkNeedGo C ned) fun x => ?_
  rcases x with ⟨n0, n1⟩
  exact C.bind (C.join _ hQ) fun _ => C.bind (C.kid _ _ h0) fun _ => C.bind (C.kid _ _ h1) fun _ => C.pure _

/-- `+fork-sure`. -/
theorem fw_forkSure {E : Nat → Prop} {o o0 o1 : Nat} (sur : Sure S) (hQ : Q sur.ned) (h0 : E o0) (h1 : E o1) :
    P E (Sure S × Sure S) (forkSure sur o o0 o1) := by
  unfold forkSure
  refine C.bind (fw_forkNeed C _ hQ h0 h1) fun x => ?_
  rcases x with ⟨n0, n1⟩
  exact C.pure _

end Need

section Walk
variable {P : (Nat → Prop) → (α : Type) → CM Map α → Prop} {Q : Need → Prop} {T : Lazy S → Prop}
  (C : ForkSteps P Q T)
include C

mutual
/-- **The walk of `+fork`'s loop**: at its two kids, the tree's entries, and labels it makes. -/
theorem fw_forkLoop (rc : Nat) : ∀ (l : Lazy S) (E : Nat → Prop) (o o0 o1 : Nat), E o0 → E o1 →
    (∀ e ∈ entries l, E e.1) → T l → P E (Lazy S × Lazy S) (forkLoop rc l o o0 o1)
  | mk sur fk bd, E, o, o0, o1, h0, h1, he, hT => by
    rw [forkLoop]
    obtain ⟨hf, hb⟩ := fb_entries_mk he
    obtain ⟨hs, tf, tb⟩ := C.tree hT
    refine C.bind (fw_forkSure C.toNeedSteps sur hs h0 h1) fun x => ?_
    rcases x with ⟨s0, s1⟩
    refine C.bind (fw_forkForks rc fk E hf tf) fun x => ?_
    rcases x with ⟨f0, f1⟩
    refine C.bind (fw_forkBonds rc bd E hb tb) fun x => ?_
    rcases x with ⟨b0, b1⟩
    exact C.pure _

/-- Its `spin-split` over the forks. -/
theorem fw_forkForks (rc : Nat) : ∀ (l : List (ForkE S)) (E : Nat → Prop), (∀ e ∈ forkEntries l, E e.1) →
    (∀ e ∈ l, T e.1.2 ∧ T e.2.2) → P E (List (ForkE S) × List (ForkE S)) (forkForks rc l)
  | [], E, _, _ => by rw [forkForks]; exact C.pure _
  | ((oy, y), (on, n)) :: rest, E, h, hT => by
    rw [forkForks]
    obtain ⟨⟨hy, hy'⟩, ⟨hn, hn'⟩, hr⟩ := fb_entries_fork h
    obtain ⟨ty, tn⟩ := hT _ List.mem_cons_self
    refine C.ooF fun o0ky => C.ooF fun o1ky => C.ooF fun o0kn => C.ooF fun o1kn => C.ooF fun oi2y =>
      C.ooF fun oi2n => ?_
    refine C.bind (C.copyTag _ (by simp)) fun _ => C.bind (C.copyTag _ (by simp)) fun _ => ?_
    refine C.bind (fw_forkLoop rc y _ oi2y o0ky o1ky (by simp) (by simp) (fun e he => by simp [hy' e he]) ty)
      fun x => ?_
    rcases x with ⟨ly0, ly1⟩
    refine C.bind (fw_forkLoop rc n _ oi2n o0kn o1kn (by simp) (by simp) (fun e he => by simp [hn' e he]) tn)
      fun x => ?_
    rcases x with ⟨ln0, ln1⟩
    refine C.bind (C.proxy _ _) fun _ => C.bind (C.proxy _ _) fun _ => C.bind (C.brz _ _ _) fun _ =>
      C.bind (C.brz _ _ _) fun _ => ?_
    refine C.bind (C.insertHop _ (by simp [hy]) (by simp)) fun _ =>
      C.bind (C.insertHop _ (by simp [hn]) (by simp)) fun _ => ?_
    refine C.bind (C.mono (fw_forkForks rc rest E hr fun e he => hT e (List.mem_cons_of_mem _ he))
      fun x hx => by simp [hx]) fun x => ?_
    rcases x with ⟨r0, r1⟩
    exact C.pure _

/-- Its `spin-split` over the bonds. -/
theorem fw_forkBonds (rc : Nat) : ∀ (l : List (Nat × Lazy S)) (E : Nat → Prop), (∀ e ∈ bondEntries l, E e.1) →
    (∀ e ∈ l, T e.2) → P E (List (Nat × Lazy S) × List (Nat × Lazy S)) (forkBonds rc l)
  | [], E, _, _ => by rw [forkBonds]; exact C.pure _
  | (ob, lb) :: rest, E, h, hT => by
    rw [forkBonds]
    obtain ⟨⟨ho, hl⟩, hr⟩ := fb_entries_bond h
    refine C.ooF fun o0k => C.ooF fun o1k => C.ooF fun oi2 => ?_
    refine C.bind (C.copyTag _ (by simp)) fun _ => ?_
    refine C.bind (fw_forkLoop rc lb _ oi2 o0k o1k (by simp) (by simp) (fun e he => by simp [hl e he])
      (hT _ List.mem_cons_self)) fun x => ?_
    rcases x with ⟨l0, l1⟩
    refine C.bind (C.proxy _ _) fun _ => C.bind (C.brz _ _ _) fun _ => ?_
    refine C.bind (C.insertHop _ (by simp [ho]) (by simp)) fun _ => ?_
    refine C.bind (C.mono (fw_forkBonds rc rest E hr fun e he => hT e (List.mem_cons_of_mem _ he))
      fun x hx => by simp [hx]) fun x => ?_
    rcases x with ⟨r0, r1⟩
    exact C.pure _
end

/-- **`+fork`**: at the entries of the goal's tree and labels it makes. -/
theorem fw_forkL {E : Nat → Prop} {nex : NextL S} {rc : Nat} (he : ∀ e ∈ entries nex.laz, E e.1) (hT : T nex.laz) :
    P E (NextL S × NextL S) (forkL nex rc) := by
  unfold forkL
  refine C.ooF fun o0 => C.ooF fun o1 => ?_
  split
  · exact C.fail
  · refine C.bind (fw_forkLoop C rc _ _ _ _ _ (by simp) (by simp) (fun e h => by simp [he e h]) hT) fun x => ?_
    rcases x with ⟨l0, l1⟩
    exact C.pure _

end Walk

end Comp
end SkaModel
end Formalization
