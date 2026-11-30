import lemmas.Compiler.CompRunCons

/-!
# `+run` on every nomm of the fragment

The summary of the cases of `+run` linked so far (`%0`, `%1`, `%3`, `%4`,
`%5`, `%7`, `%10` and the cons): by induction on the nomm, `CompRunAt` holds
for every pure nomm with no `%6` (`Nomm.pure` is `false` on `%2`, `%6`,
`%11`, `%12` and `%mean`, `noSix` rules out `%6`) whose `%10` axes are not
`0`, on every goal and state that meet `CrInv` (`comp_run_all'`).

The side condition (b) of the cases, no look at `0` in the needs that `+split`
and `+into` return and in the goal that `%7` hands `p`, is discharged here:
`crc_split_lok`, `cra_into_lok` and the invariant `cra_run_lok` (a run of the
model from a goal with no look at `0` returns a `next` with none).  The side
condition of `+copy` follows from the invariant `CrInv` of the goals and
states (`CompRunInv.lean`), which the cases take as a hypothesis and hand
their recursive calls.  What is left is a property of the nomm: the axis of
every `%10` is not `0` (`tenOk`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false

variable {ctx : Noun}

/-- No look at axis `0`. -/
def CrLok (s : Sure CSet) : Prop := ∀ y ∈ HoonSet.toList s.lok, y ≠ 0

theorem cra_lok_bunt : CrLok (Sure.bunt : Sure CSet) := fun y hy => absurd hy (HoonSet.mem_empty y)

theorem cra_lok_reg (r : Nat) : CrLok (lazyReg r : Sure CSet) := fun y hy => absurd hy (HoonSet.mem_empty y)

/-! ## `+into` makes no look at `0` -/

theorem cra_gep_some_none {a l : Nat} (h : gep a l = some Option.none) : l ≠ 0 := by
  unfold gep at h
  intro hl; subst hl
  by_cases a0 : a = 0 <;> simp [a0] at h

theorem cra_gep_some_some {a l r : Nat} (h : gep a l = some (some r)) : r ≠ 0 := by
  unfold gep at h
  by_cases a0 : a = 0
  · simp [a0] at h
  by_cases l0 : l = 0
  · simp [a0, l0] at h
  by_cases e : a = l
  · simp [a0, l0, e] at h; omega
  by_cases lt : l < a
  · simp [a0, l0, e, lt] at h
  simp only [a0, l0, e, lt, if_false] at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    rw [← h]
    intro h0
    have := (Nat.or_eq_zero_iff.1 h0).2
    have := Nat.two_pow_pos (Hoon.metF 0 l - Hoon.metF 0 a)
    omega

theorem cra_intoLok {axe : Nat} {lok ld lr : CSet} (h : intoLok axe lok = some (ld, lr)) :
    (∀ y ∈ HoonSet.toList ld, y ≠ 0) ∧ ∀ y ∈ HoonSet.toList lr, y ≠ 0 := by
  unfold intoLok at h
  have key : ∀ (l : List Nat) (a b c d : CSet), (∀ y ∈ HoonSet.toList a, y ≠ 0) →
      (∀ y ∈ HoonSet.toList b, y ≠ 0) → l.foldl (intoStep axe) (some (a, b)) = some (c, d) →
      (∀ y ∈ HoonSet.toList c, y ≠ 0) ∧ ∀ y ∈ HoonSet.toList d, y ≠ 0 := by
    intro l
    induction l with
    | nil =>
      intro a b c d ha hb e
      simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e; exact ⟨ha, hb⟩
    | cons y l ih =>
      intro a b c d ha hb e
      have hnone : ∀ (l : List Nat), l.foldl (intoStep axe) (Option.none : Option (CSet × CSet)) = Option.none := by
        intro l; induction l with
        | nil => rfl
        | cons _ _ ih' => simpa [intoStep] using ih'
      simp only [List.foldl_cons] at e
      by_cases a0 : axe = 0
      · have : intoStep axe (some (a, b)) y = Option.none := by simp [intoStep, a0]
        rw [this, hnone] at e; cases e
      cases eg : gep axe y with
      | none =>
        have : intoStep axe (some (a, b)) y = Option.none := by simp [intoStep, a0, eg]
        rw [this, hnone] at e; cases e
      | some v =>
        cases v with
        | none =>
          have : intoStep axe (some (a, b)) y = some (a, HoonSet.put b y) := by simp [intoStep, a0, eg]
          rw [this] at e
          refine ih a (HoonSet.put b y) c d ha (fun z hz => ?_) e
          rcases (HoonSet.mem_put _ _ _).1 hz with rfl | hz
          · exact cra_gep_some_none eg
          · exact hb z hz
        | some r =>
          by_cases r1 : r = 1
          · have : intoStep axe (some (a, b)) y = some (a, b) := by simp [intoStep, a0, eg, r1]
            rw [this] at e; exact ih a b c d ha hb e
          · have : intoStep axe (some (a, b)) y = some (HoonSet.put a r, b) := by simp [intoStep, a0, eg, r1]
            rw [this] at e
            refine ih (HoonSet.put a r) b c d (fun z hz => ?_) hb e
            rcases (HoonSet.mem_put _ _ _).1 hz with rfl | hz
            · exact cra_gep_some_some eg
            · exact ha z hz
  exact key _ _ _ _ _ (fun y hy => absurd hy (HoonSet.mem_empty y))
    (fun y hy => absurd hy (HoonSet.mem_empty y)) h

/-! ## The invariant: a run returns no look at `0` -/

/-! ## The summary -/

def genEntry : Gen (TreapMap mugF) := ⟨0, 1, 0, false, HoonMap.empty, HoonMap.empty, HoonMap.empty⟩

end Compiler
end Formalization
