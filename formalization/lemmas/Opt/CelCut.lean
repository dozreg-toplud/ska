import lemmas.Opt.CelView

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The cell guard of a list of ops: the checker `SplitsIn` (track OPT, run one; (CEL))

`+soft-cut` emits a `%cel` of a register once per part (its table `chk`) and then `%hed` / `%tal` of the register
at any later point of the same list of ops.  The law of `+soft-cut` is therefore stated with a checker that walks
a list of ops with the set of registers known to hold a cell.  This file holds the checker and its list facts; the
law of `softCutM` over it is `softCut_cel` of `lemmas/Opt/CelCutLaw.lean`.

* `celStep C p`: the set after the op `p`: a `%cel v` puts `v` in, a write of `v` takes `v` out.
* `celAfter C ops`: the set after the list.
* `SplitsIn C ops`: every `%hed` / `%tal` of the list takes apart a register of the set at its point.
* `splitsIn_append`, `celAfter_append`, `celAfter_mem`, `celAfter_keep`, `SplitsIn.mono`, `celAfter_mono`.
* **`splitsIn_guard`**: a split of a checked list is of a register of the starting set that no op before wrote,
  or it is behind a `%cel` of its register in the list, with no write of the register between.
* `splitsIn_body`, **`celLocal_of_splitsIn`**: a view whose every body passes the checker from the empty set has
  the cell guard in the local form (`CelLocal`, first disjunct).
* **`celLocal_ext`**: the general step (ops behind bodies, new blocks, changed ends), for the steps of `+soft-emit`
  with tries: a block that had a jump from an end that is no `%clq` never relied on its jumps.
* `splitsIn_nosplit`, `celAfter_guard`, **`celLocal_tail`**: ops put behind the body of one block keep `CelLocal`
  when they pass the checker from the set behind the body (the step of `+soft-emit` into its head block).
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

/-- Ops with no `%hed` / `%tal` pass the checker from any set. -/
theorem splitsIn_nosplit : ∀ {ops : List Pole} {C : Nat → Prop}, (∀ p ∈ ops, Glue.splitReg p = Option.none) →
    SplitsIn C ops
  | [], _, _ => trivial
  | p :: _, _, h =>
    ⟨fun s hs => (by rw [h p (by simp)] at hs; cases hs),
      splitsIn_nosplit (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

/-- A register of the set after a list: it was in the set and no op wrote it, or the list has its `%cel` with no
write of the register behind. -/
theorem celAfter_guard : ∀ {body : List Pole} {C : Nat → Prop} {s : Nat}, celAfter C body s →
    (C s ∧ ∀ q ∈ body, aliasDst q ≠ Option.some s) ∨
    ∃ j : Nat, body[j]? = Option.some (Pole.cel s) ∧
      ∀ l, j < l → ∀ q, body[l]? = Option.some q → aliasDst q ≠ Option.some s
  | [], _, _, h => Or.inl ⟨h, fun q hq => absurd hq List.not_mem_nil⟩
  | p :: body, C, s, h => by
    rcases celAfter_guard (body := body) (C := celStep C p) h with ⟨hc, hw⟩ | ⟨j, hj, hjw⟩
    · rcases hc with e | ⟨hc, hd⟩
      · refine Or.inr ⟨0, by simp [e], ?_⟩
        intro l hl q hq
        have hl0 : l ≠ 0 := by omega
        obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
        simp only [List.getElem?_cons_succ] at hq
        exact hw q (List.mem_of_getElem? hq)
      · refine Or.inl ⟨hc, fun q hq => ?_⟩
        rcases List.mem_cons.1 hq with e | hq
        · rw [e]; exact hd
        · exact hw q hq
    · refine Or.inr ⟨j + 1, by simpa using hj, ?_⟩
      intro l hl q hq
      have hl0 : l ≠ 0 := by omega
      obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
      simp only [List.getElem?_cons_succ] at hq
      exact hjw l' (by omega) q hq

/-- **Ops put behind the body of one block keep the local form of the cell guard**, when they pass the checker
from the set behind the body: the other blocks and every end are as before, and the block takes no new
parameter. -/
theorem celLocal_tail {V V' : Nat → Option Blob} {ent o : Nat} {b b' : Blob} {ops : List Pole}
    (hV : CelLocal V ent) (hb : V o = Option.some b) (hb' : V' o = Option.some b')
    (hne : ∀ k, k ≠ o → V' k = V k) (ebody : b'.body = b.body ++ ops) (efin : b'.fin = b.fin)
    (hpar : ∀ x, x ∈ b'.par → x ∈ b.par) (hops : SplitsIn (celAfter (fun _ => False) b.body) ops) :
    CelLocal V' ent := by
  have hfin : ∀ o' c', V' o' = Option.some c' → ∃ c, V o' = Option.some c ∧ c'.fin = c.fin := by
    intro o' c' hc
    by_cases e : o' = o
    · rw [e, hb'] at hc; cases hc; exact ⟨b, by rw [e]; exact hb, efin⟩
    · rw [hne o' e] at hc; exact ⟨c', hc, rfl⟩
  have hyes : ∀ k s, (∀ o' b' j, V o' = Option.some b' → j ∈ getJmps b'.fin → j.there = k → ClqYes b'.fin s k) →
      ∀ o' b' j, V' o' = Option.some b' → j ∈ getJmps b'.fin → j.there = k → ClqYes b'.fin s k := by
    intro k s h o' c' j hc hj hk
    obtain ⟨c0, hc0, ef⟩ := hfin o' c' hc
    rw [ef] at hj ⊢
    exact h o' c0 j hc0 hj hk
  intro k c i p s hc hp hs
  by_cases e : k = o
  · rw [e, hb'] at hc
    cases hc
    rw [ebody] at hp ⊢
    by_cases hi : i < b.body.length
    · have hp0 : b.body[i]? = Option.some p := by rw [List.getElem?_append_left hi] at hp; exact hp
      rcases hV o b i p s hb hp0 hs with ⟨j, hj, hjc, hjw⟩ | ⟨h0, he, hpr, hw, hy⟩
      · left
        refine ⟨j, hj, ?_, ?_⟩
        · rw [List.getElem?_append_left (by omega)]; exact hjc
        · intro l hl hli q hq
          rw [List.getElem?_append_left (by omega)] at hq
          exact hjw l hl hli q hq
      · right
        refine ⟨by rw [e]; exact h0, by rw [e]; exact he, fun hm => hpr (hpar _ hm), ?_,
          by rw [e]; exact hyes _ s hy⟩
        show ∀ l, l < i → ∀ q, (b.body ++ ops)[l]? = Option.some q → aliasDst q ≠ Option.some s
        intro l hl q hq
        rw [List.getElem?_append_left (by omega)] at hq
        exact hw l hl q hq
    · have hi' : b.body.length ≤ i := Nat.le_of_not_lt hi
      have hp0 : ops[i - b.body.length]? = Option.some p := by
        rw [List.getElem?_append_right hi'] at hp; exact hp
      left
      rcases splitsIn_guard hops hp0 hs with ⟨hc, hw⟩ | ⟨j, hj, hjc, hjw⟩
      · rcases celAfter_guard hc with ⟨hf, _⟩ | ⟨j, hjc, hjw⟩
        · exact hf.elim
        · have hjl : j < b.body.length := by
            rcases Nat.lt_or_ge j b.body.length with h | h
            · exact h
            · rw [List.getElem?_eq_none h] at hjc; cases hjc
          refine ⟨j, by omega, by rw [List.getElem?_append_left hjl]; exact hjc, ?_⟩
          intro l hl hli q hq
          by_cases hll : l < b.body.length
          · rw [List.getElem?_append_left hll] at hq; exact hjw l hl q hq
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hll)] at hq
            exact hw (l - b.body.length) (by omega) q hq
      · refine ⟨j + b.body.length, by omega, ?_, ?_⟩
        · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hjc
        · intro l hl hli q hq
          rw [List.getElem?_append_right (by omega)] at hq
          exact hjw (l - b.body.length) (by omega) (by omega) q hq
  · rw [hne k e] at hc
    rcases hV k c i p s hc hp hs with h1 | ⟨h0, he, hpr, hw, hy⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h0, he, hpr, hw, hyes _ s hy⟩

/-- **The general step of the local form**, for a step that puts ops behind bodies, makes new blocks and changes
ends.  An old block keeps its body as a prefix and takes no new parameter, and its new ops pass the checker from
the set behind the old body; a new block has the clause of `CelLocal` in the new view; a jump of the new view is
of an end that is as before, or goes to a new block, or goes to a block that had a jump from an end that is no
`%clq` (such a block never relied on its jumps). -/
theorem celLocal_ext {V V' : Nat → Option Blob} {ent : Nat} (hV : CelLocal V ent)
    (hold : ∀ k b, V k = Option.some b → ∃ b' ops, V' k = Option.some b' ∧ b'.body = b.body ++ ops ∧
      (∀ x, x ∈ b'.par → x ∈ b.par) ∧ SplitsIn (celAfter (fun _ => False) b.body) ops)
    (hnew : ∀ k b' i p s, V k = Option.none → V' k = Option.some b' → b'.body[i]? = Option.some p →
      Glue.splitReg p = Option.some s →
      (∃ j : Nat, j < i ∧ b'.body[j]? = Option.some (Pole.cel s) ∧
        ∀ l, j < l → l < i → ∀ q, b'.body[l]? = Option.some q → aliasDst q ≠ Option.some s) ∨
      (k ≠ 0 ∧ k ≠ ent ∧ s ∉ b'.par ∧ NoWriteBefore b'.body i s ∧
        ∀ o' c' j, V' o' = Option.some c' → j ∈ getJmps c'.fin → j.there = k → ClqYes c'.fin s k))
    (hedge : ∀ o' c' j, V' o' = Option.some c' → j ∈ getJmps c'.fin →
      (∃ c, V o' = Option.some c ∧ c'.fin = c.fin) ∨ V j.there = Option.none ∨
      ∃ o0 c0 j0, V o0 = Option.some c0 ∧ j0 ∈ getJmps c0.fin ∧ j0.there = j.there ∧
        ∀ s z w, c0.fin ≠ Termin.clq s z w) :
    CelLocal V' ent := by
  intro k c i p s hc hp hs
  cases hk : V k with
  | none => exact hnew k c i p s hk hc hp hs
  | some b =>
    obtain ⟨b', ops, hb', ebody, hpar, hops⟩ := hold k b hk
    rw [hb'] at hc
    cases hc
    rw [ebody] at hp ⊢
    by_cases hi : i < b.body.length
    · have hp0 : b.body[i]? = Option.some p := by rw [List.getElem?_append_left hi] at hp; exact hp
      rcases hV k b i p s hk hp0 hs with ⟨j, hj, hjc, hjw⟩ | ⟨h0, he, hpr, hw, hy⟩
      · left
        refine ⟨j, hj, ?_, ?_⟩
        · rw [List.getElem?_append_left (by omega)]; exact hjc
        · intro l hl hli q hq
          rw [List.getElem?_append_left (by omega)] at hq
          exact hjw l hl hli q hq
      · right
        refine ⟨h0, he, fun hm => hpr (hpar _ hm), ?_, ?_⟩
        · show ∀ l, l < i → ∀ q, (b.body ++ ops)[l]? = Option.some q → aliasDst q ≠ Option.some s
          intro l hl q hq
          rw [List.getElem?_append_left (by omega)] at hq
          exact hw l hl q hq
        · intro o' c' j hc' hj hjk
          rcases hedge o' c' j hc' hj with ⟨c0, hc0, ef⟩ | hn | ⟨o0, c0, j0, hc0, hj0, e0, hncl⟩
          · rw [ef] at hj ⊢
            exact hy o' c0 j hc0 hj hjk
          · rw [hjk, hk] at hn; cases hn
          · obtain ⟨z, w, ecl, _⟩ := hy o0 c0 j0 hc0 hj0 (e0.trans hjk)
            exact absurd ecl (hncl s z w)
    · have hi' : b.body.length ≤ i := Nat.le_of_not_lt hi
      have hp0 : ops[i - b.body.length]? = Option.some p := by
        rw [List.getElem?_append_right hi'] at hp; exact hp
      left
      rcases splitsIn_guard hops hp0 hs with ⟨hc, hw⟩ | ⟨j, hj, hjc, hjw⟩
      · rcases celAfter_guard hc with ⟨hf, _⟩ | ⟨j, hjc, hjw⟩
        · exact hf.elim
        · have hjl : j < b.body.length := by
            rcases Nat.lt_or_ge j b.body.length with h | h
            · exact h
            · rw [List.getElem?_eq_none h] at hjc; cases hjc
          refine ⟨j, by omega, by rw [List.getElem?_append_left hjl]; exact hjc, ?_⟩
          intro l hl hli q hq
          by_cases hll : l < b.body.length
          · rw [List.getElem?_append_left hll] at hq; exact hjw l hl q hq
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hll)] at hq
            exact hw (l - b.body.length) (by omega) q hq
      · refine ⟨j + b.body.length, by omega, ?_, ?_⟩
        · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hjc
        · intro l hl hli q hq
          rw [List.getElem?_append_right (by omega)] at hq
          exact hjw (l - b.body.length) (by omega) (by omega) q hq

/-! ## The in-body guard of one body, and the step with rewritten bodies -/

/-- **The in-body guard**: every `%hed` / `%tal` of the body is behind a `%cel` of its register in the body, with
no write of the register between.  A block with such a body relies on no jump into it. -/
def GuardIn (body : List Pole) : Prop :=
  ∀ i p s, body[i]? = Option.some p → Glue.splitReg p = Option.some s →
    ∃ j : Nat, j < i ∧ body[j]? = Option.some (Pole.cel s) ∧
      ∀ l, j < l → l < i → ∀ q, body[l]? = Option.some q → aliasDst q ≠ Option.some s

theorem guardIn_of_splitsIn {body : List Pole} (h : SplitsIn (fun _ => False) body) : GuardIn body :=
  fun _ _ _ hp hs => splitsIn_body h hp hs

theorem guardIn_nosplit {body : List Pole} (h : ∀ p ∈ body, Glue.splitReg p = Option.none) : GuardIn body :=
  guardIn_of_splitsIn (splitsIn_nosplit h)

theorem guardIn_nil : GuardIn [] := guardIn_nosplit (fun _ hp => absurd hp List.not_mem_nil)

/-- A split among the ops put behind a prefix that pass the checker from the set behind the prefix. -/
theorem guard_tail {pre ops : List Pole} (hops : SplitsIn (celAfter (fun _ => False) pre) ops) {i : Nat} {p : Pole}
    {s : Nat} (hi : pre.length ≤ i) (hp : (pre ++ ops)[i]? = Option.some p)
    (hs : Glue.splitReg p = Option.some s) :
    ∃ j : Nat, j < i ∧ (pre ++ ops)[j]? = Option.some (Pole.cel s) ∧
      ∀ l, j < l → l < i → ∀ q, (pre ++ ops)[l]? = Option.some q → aliasDst q ≠ Option.some s := by
  have hp0 : ops[i - pre.length]? = Option.some p := by
    rw [List.getElem?_append_right hi] at hp; exact hp
  rcases splitsIn_guard hops hp0 hs with ⟨hc, hw⟩ | ⟨j, hj, hjc, hjw⟩
  · rcases celAfter_guard hc with ⟨hf, _⟩ | ⟨j, hjc, hjw⟩
    · exact hf.elim
    · have hjl : j < pre.length := by
        rcases Nat.lt_or_ge j pre.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hjc; cases hjc
      refine ⟨j, by omega, by rw [List.getElem?_append_left hjl]; exact hjc, ?_⟩
      intro l hl hli q hq
      by_cases hll : l < pre.length
      · rw [List.getElem?_append_left hll] at hq; exact hjw l hl q hq
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hll)] at hq
        exact hw (l - pre.length) (by omega) q hq
  · refine ⟨j + pre.length, by omega, ?_, ?_⟩
    · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hjc
    · intro l hl hli q hq
      rw [List.getElem?_append_right (by omega)] at hq
      exact hjw (l - pre.length) (by omega) (by omega) q hq

/-- A body with the in-body guard keeps it when a tail is replaced by ops that pass the checker from the set behind
the kept prefix. -/
theorem guardIn_ext {pre drop ops : List Pole} (h : GuardIn (pre ++ drop))
    (hops : SplitsIn (celAfter (fun _ => False) pre) ops) : GuardIn (pre ++ ops) := by
  intro i p s hp hs
  by_cases hi : i < pre.length
  · have hp0 : (pre ++ drop)[i]? = Option.some p := by
      rw [List.getElem?_append_left hi] at hp ⊢; exact hp
    obtain ⟨j, hj, hjc, hjw⟩ := h i p s hp0 hs
    refine ⟨j, hj, ?_, fun l hl hli q hq => ?_⟩
    · rw [List.getElem?_append_left (by omega)] at hjc ⊢; exact hjc
    · rw [List.getElem?_append_left (by omega)] at hq
      exact hjw l hl hli q (by rw [List.getElem?_append_left (by omega)]; exact hq)
  · exact guard_tail hops (Nat.le_of_not_lt hi) hp hs

/-- **The step of the local form with rewritten bodies**, for the steps of `+soft-emit` with tries.  An old block
keeps a prefix of its body and takes no new parameter, and the ops put behind the prefix pass the checker from the
set behind it; a new block has the clause of `CelLocal` in the new view; a jump of the new view is of an end that
is as before, or goes to no old block, or goes to an old block whose body has the in-body guard (such a block
relies on no jump). -/
theorem celLocal_step {V V' : Nat → Option Blob} {ent : Nat} (hV : CelLocal V ent)
    (hold : ∀ k b, V k = Option.some b → ∃ b' pre drop ops, V' k = Option.some b' ∧ b.body = pre ++ drop ∧
      b'.body = pre ++ ops ∧ (∀ x, x ∈ b'.par → x ∈ b.par) ∧ SplitsIn (celAfter (fun _ => False) pre) ops)
    (hnew : ∀ k b' i p s, V k = Option.none → V' k = Option.some b' → b'.body[i]? = Option.some p →
      Glue.splitReg p = Option.some s →
      (∃ j : Nat, j < i ∧ b'.body[j]? = Option.some (Pole.cel s) ∧
        ∀ l, j < l → l < i → ∀ q, b'.body[l]? = Option.some q → aliasDst q ≠ Option.some s) ∨
      (k ≠ 0 ∧ k ≠ ent ∧ s ∉ b'.par ∧ NoWriteBefore b'.body i s ∧
        ∀ o' c' j, V' o' = Option.some c' → j ∈ getJmps c'.fin → j.there = k → ClqYes c'.fin s k))
    (hedge : ∀ o' c' j, V' o' = Option.some c' → j ∈ getJmps c'.fin →
      (∃ c, V o' = Option.some c ∧ c'.fin = c.fin) ∨ ∀ c0, V j.there = Option.some c0 → GuardIn c0.body) :
    CelLocal V' ent := by
  intro k c i p s hc hp hs
  cases hk : V k with
  | none => exact hnew k c i p s hk hc hp hs
  | some b =>
    obtain ⟨b', pre, drop, ops, hb', eb, eb', hpar, hops⟩ := hold k b hk
    rw [hb'] at hc
    cases hc
    rw [eb'] at hp ⊢
    by_cases hi : i < pre.length
    · have tr : ∀ l, l < pre.length → (pre ++ ops)[l]? = b.body[l]? := fun l hl => by
        rw [eb, List.getElem?_append_left hl, List.getElem?_append_left hl]
      have hp0 : b.body[i]? = Option.some p := by rw [← tr i hi]; exact hp
      have first : (∃ j : Nat, j < i ∧ b.body[j]? = Option.some (Pole.cel s) ∧
          ∀ l, j < l → l < i → ∀ q, b.body[l]? = Option.some q → aliasDst q ≠ Option.some s) →
          ∃ j : Nat, j < i ∧ (pre ++ ops)[j]? = Option.some (Pole.cel s) ∧
            ∀ l, j < l → l < i → ∀ q, (pre ++ ops)[l]? = Option.some q → aliasDst q ≠ Option.some s := by
        rintro ⟨j, hj, hjc, hjw⟩
        refine ⟨j, hj, by rw [tr j (by omega)]; exact hjc, fun l hl hli q hq => ?_⟩
        rw [tr l (by omega)] at hq
        exact hjw l hl hli q hq
      by_cases hex : ∃ o' c' j, V' o' = Option.some c' ∧ j ∈ getJmps c'.fin ∧ j.there = k ∧
          ¬ ∃ c, V o' = Option.some c ∧ c'.fin = c.fin
      · obtain ⟨o', c', j, hc', hj, hjk, hne⟩ := hex
        rcases hedge o' c' j hc' hj with h1 | h2
        · exact absurd h1 hne
        · exact Or.inl (first (h2 b (by rw [hjk]; exact hk) i p s hp0 hs))
      · rcases hV k b i p s hk hp0 hs with h1 | ⟨h0, he, hpr, hw, hy⟩
        · exact Or.inl (first h1)
        · right
          refine ⟨h0, he, fun hm => hpr (hpar _ hm), ?_, ?_⟩
          · show ∀ l, l < i → ∀ q, (pre ++ ops)[l]? = Option.some q → aliasDst q ≠ Option.some s
            intro l hl q hq
            rw [tr l (by omega)] at hq
            exact hw l hl q hq
          · intro o' c' j hc' hj hjk
            have hsame : ∃ c, V o' = Option.some c ∧ c'.fin = c.fin :=
              Classical.byContradiction fun hn => hex ⟨o', c', j, hc', hj, hjk, hn⟩
            obtain ⟨c0, hc0, ef⟩ := hsame
            rw [ef] at hj ⊢
            exact hy o' c0 j hc0 hj hjk
    · exact Or.inl (guard_tail hops (Nat.le_of_not_lt hi) hp hs)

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
#check @Formalization.SkaModel.Opt.celLocal_tail
#print axioms Formalization.SkaModel.Opt.celLocal_tail
#check @Formalization.SkaModel.Opt.celLocal_ext
#print axioms Formalization.SkaModel.Opt.celLocal_ext
#check @Formalization.SkaModel.Opt.celLocal_step
#print axioms Formalization.SkaModel.Opt.celLocal_step
#print axioms Formalization.SkaModel.Opt.guardIn_ext
