import lemmas.Opt.CelView

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The cell guard of a list of ops: the checker `SplitsIn` (track OPT, run one; (CEL))

`+soft-cut` emits a `%cel` of a register once per part (its table `chk`) and then `%hed` / `%tal` of the register
at any later point of the same list of ops.  The law of `+soft-cut` is therefore stated with a checker that walks
a list of ops with the set of registers known to hold a cell.  This file holds the checker and its list facts; the
law of `softCutM` over it is NOT here (its statement is in the track's resume notes).

* `celStep C p`: the set after the op `p`: a `%cel v` puts `v` in, a write of `v` takes `v` out.
* `celAfter C ops`: the set after the list.
* `SplitsIn C ops`: every `%hed` / `%tal` of the list takes apart a register of the set at its point.
* `splitsIn_append`, `celAfter_append`, `celAfter_mem`, `celAfter_keep`, `SplitsIn.mono`, `celAfter_mono`.
* **`splitsIn_guard`**: a split of a checked list is of a register of the starting set that no op before wrote,
  or it is behind a `%cel` of its register in the list, with no write of the register between.
* `splitsIn_body`, **`celLocal_of_splitsIn`**: a view whose every body passes the checker from the empty set has
  the cell guard in the local form (`CelLocal`, first disjunct).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Comp Formalization.SkaModel.Total
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Glue Formalization.SkaModel.Path Formalization.Compiler Formalization.Hoon

/-- The registers known to hold a cell, after one op: a `%cel v` puts `v` in, a write of `v` takes `v` out. -/
def celStep (C : Nat → Prop) (p : Pole) : Nat → Prop :=
  fun v => p = Pole.cel v ∨ (C v ∧ aliasDst p ≠ Option.some v)

/-- The registers known to hold a cell, after a list of ops. -/
def celAfter : (Nat → Prop) → List Pole → Nat → Prop
  | C, [] => C
  | C, p :: ops => celAfter (celStep C p) ops

/-- **The checker**: every `%hed` / `%tal` of the list takes apart a register known to hold a cell at its point. -/
def SplitsIn : (Nat → Prop) → List Pole → Prop
  | _, [] => True
  | C, p :: ops => (∀ s, Glue.splitReg p = Option.some s → C s) ∧ SplitsIn (celStep C p) ops

theorem splitsIn_cons {C : Nat → Prop} {p : Pole} {ops : List Pole} :
    SplitsIn C (p :: ops) ↔ (∀ s, Glue.splitReg p = Option.some s → C s) ∧ SplitsIn (celStep C p) ops := Iff.rfl

theorem celAfter_cons {C : Nat → Prop} {p : Pole} {ops : List Pole} :
    celAfter C (p :: ops) = celAfter (celStep C p) ops := rfl

theorem celAfter_append : ∀ (a b : List Pole) (C : Nat → Prop), celAfter C (a ++ b) = celAfter (celAfter C a) b
  | [], _, _ => rfl
  | p :: a, b, C => by
    rw [List.cons_append, celAfter_cons, celAfter_cons, celAfter_append a b]

theorem splitsIn_append : ∀ {a b : List Pole} {C : Nat → Prop},
    SplitsIn C (a ++ b) ↔ SplitsIn C a ∧ SplitsIn (celAfter C a) b
  | [], b, C => by
    constructor
    · intro h; exact ⟨trivial, h⟩
    · intro h; exact h.2
  | p :: a, b, C => by
    rw [List.cons_append, splitsIn_cons, splitsIn_cons, celAfter_cons, splitsIn_append (a := a), and_assoc]

theorem celStep_mono {C C' : Nat → Prop} (h : ∀ v, C v → C' v) (p : Pole) : ∀ v, celStep C p v → celStep C' p v :=
  fun v hv => hv.imp id (fun hc => ⟨h v hc.1, hc.2⟩)

theorem SplitsIn.mono : ∀ {ops : List Pole} {C C' : Nat → Prop}, (∀ v, C v → C' v) → SplitsIn C ops →
    SplitsIn C' ops
  | [], _, _, _, _ => trivial
  | p :: _, _, _, h, ⟨h1, h2⟩ => ⟨fun s hs => h s (h1 s hs), SplitsIn.mono (celStep_mono h p) h2⟩

theorem celAfter_mono : ∀ {ops : List Pole} {C C' : Nat → Prop}, (∀ v, C v → C' v) →
    ∀ v, celAfter C ops v → celAfter C' ops v
  | [], _, _, h, v, hv => h v hv
  | p :: ops, _, _, h, v, hv => celAfter_mono (ops := ops) (celStep_mono h p) v hv

/-- A register of the set after a list was in the set before, or the list has its `%cel`. -/
theorem celAfter_mem : ∀ {ops : List Pole} {C : Nat → Prop} {v : Nat}, celAfter C ops v →
    C v ∨ Pole.cel v ∈ ops
  | [], _, _, h => Or.inl h
  | p :: ops, C, v, h => by
    rcases celAfter_mem (ops := ops) (C := celStep C p) h with (e | hc) | hm
    · exact Or.inr (by rw [e]; simp)
    · exact Or.inl hc.1
    · exact Or.inr (List.mem_cons_of_mem _ hm)

/-- A register of the set that no op of the list writes is in the set after the list. -/
theorem celAfter_keep : ∀ {ops : List Pole} {C : Nat → Prop} {v : Nat}, C v →
    (∀ q ∈ ops, aliasDst q ≠ Option.some v) → celAfter C ops v
  | [], _, _, h, _ => h
  | p :: ops, C, v, h, hw =>
    celAfter_keep (ops := ops) (C := celStep C p) (Or.inr ⟨h, hw p (by simp)⟩)
      (fun q hq => hw q (List.mem_cons_of_mem _ hq))

/-- **A split of a checked list**: its register is of the starting set and no op before wrote it, or it is behind
a `%cel` of the register in the list, with no write of the register between. -/
theorem splitsIn_guard : ∀ {body : List Pole} {C : Nat → Prop} {i : Nat} {p : Pole} {s : Nat},
    SplitsIn C body → body[i]? = Option.some p → Glue.splitReg p = Option.some s →
    (C s ∧ NoWriteBefore body i s) ∨
    ∃ j : Nat, j < i ∧ body[j]? = Option.some (Pole.cel s) ∧
      ∀ l, j < l → l < i → ∀ q, body[l]? = Option.some q → aliasDst q ≠ Option.some s
  | [], _, i, p, s, _, hp, _ => by simp at hp
  | c :: rest, C, 0, p, s, ⟨h1, _⟩, hp, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
    subst hp
    exact Or.inl ⟨h1 s hs, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
  | c :: rest, C, i + 1, p, s, ⟨h1, h2⟩, hp, hs => by
    simp only [List.getElem?_cons_succ] at hp
    rcases splitsIn_guard h2 hp hs with ⟨hc, hw⟩ | ⟨j, hj, hjc, hjw⟩
    · rcases hc with e | ⟨hc, hd⟩
      · refine Or.inr ⟨0, Nat.succ_pos _, by simp [e], ?_⟩
        intro l hl hli q hq
        obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
        simp only [List.getElem?_cons_succ] at hq
        exact hw l' (Nat.lt_of_succ_lt_succ hli) q hq
      · refine Or.inl ⟨hc, ?_⟩
        show ∀ l, l < i + 1 → ∀ q, (c :: rest)[l]? = Option.some q → aliasDst q ≠ Option.some s
        intro l hl q hq
        cases l with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
          subst hq; exact hd
        | succ l' =>
          simp only [List.getElem?_cons_succ] at hq
          exact hw l' (Nat.lt_of_succ_lt_succ hl) q hq
    · refine Or.inr ⟨j + 1, Nat.succ_lt_succ hj, by simpa using hjc, ?_⟩
      intro l hl hli q hq
      have hl0 : l ≠ 0 := by omega
      obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
      simp only [List.getElem?_cons_succ] at hq
      exact hjw l' (by omega) (by omega) q hq

/-- A body that passes the checker from the empty set has the in-body guard. -/
theorem splitsIn_body {body : List Pole} (h : SplitsIn (fun _ => False) body) {i : Nat} {p : Pole} {s : Nat}
    (hp : body[i]? = Option.some p) (hs : Glue.splitReg p = Option.some s) :
    ∃ j : Nat, j < i ∧ body[j]? = Option.some (Pole.cel s) ∧
      ∀ l, j < l → l < i → ∀ q, body[l]? = Option.some q → aliasDst q ≠ Option.some s := by
  rcases splitsIn_guard h hp hs with ⟨hc, _⟩ | h'
  · exact hc.elim
  · exact h'

/-- **A view whose every body passes the checker from the empty set has the cell guard in the local form.** -/
theorem celLocal_of_splitsIn {V : Nat → Option Blob} (ent : Nat)
    (h : ∀ o b, V o = Option.some b → SplitsIn (fun _ => False) b.body) : CelLocal V ent :=
  fun o b i p s hb hp hs => Or.inl (splitsIn_body (h o b hb) hp hs)

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.splitsIn_append
#check @Formalization.SkaModel.Opt.splitsIn_guard
#check @Formalization.SkaModel.Opt.celLocal_of_splitsIn
#print axioms Formalization.SkaModel.Opt.splitsIn_append
#print axioms Formalization.SkaModel.Opt.splitsIn_guard
#print axioms Formalization.SkaModel.Opt.celAfter_keep
#print axioms Formalization.SkaModel.Opt.celAfter_mem
#print axioms Formalization.SkaModel.Opt.celLocal_of_splitsIn
