module

public import proofs.Link.Hoon.Bits
public import proofs.generated.Pill.Cuts
public import proofs.Nock.CueRel
/-!
`+rub` of the pill's `hoon.hoon` (`s15/rub`, the nouns `rubGateArm`, `rubBat`,
`rubTrap` of `proofs/generated/Pill/Cuts.lean`) computes `rub` of `core/Cue.lean`:

    nock (C rubBat (C (C (A i) (A a)) c)) rubBat = (rub a i).map ..   (`rub_gate`)

an equation of options: where `rub` has no result, the Nock crashes.  The
trap of `+rub` counts the zeros from bit `i` with `?<  (gth c m)`,
`m = (met 0 a)`: it looks at the bits `i` to `i + m` and crashes past them,
and `zeros a i (a.log2 + 2)` of `rub` looks at the same bits (`a.log2 + 1 = m`
for `a > 0`; for `a = 0` both find no one bit).
-/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock Pill

/-- What `+rub` reads from its context: `+met`, `+cut`, `+bex` there and
`+gth`, `+add` (with `+dec`) in the layer below. -/
abbrev RubIn (c : Noun) : Prop :=
  MetIn c ∧ CutIn c ∧ BexIn c ∧ Below (fun t => GthIn t ∧ AddIn t) c

@[nock_exec] theorem rub_arm (c : Noun) :
    nock c rubGateArm = some (C rubBat (C (C (A 0) (A 0)) c)) := by
  nock_open rubGateArm; simp only [nock_exec]

/-! ## Bits -/

/-- `(cut 0 [i n] a)` is `bits a i n`. -/
theorem cut_bits (a i n : Nat) : a / 2 ^ (2 ^ 0 * i) % 2 ^ (2 ^ 0 * n) = bits a i n := by
  simp [bits, Nat.shiftRight_eq_div_pow]

theorem bits_one_lt (a i : Nat) : bits a i 1 < 2 := by
  unfold bits; exact Nat.mod_lt _ (by decide)

/-- No bit of `a` above `a.log2` is set. -/
theorem bits_high {a i : Nat} (h : a.log2 < i) : bits a i 1 = 0 := by
  have h2 := bits_one_lt a i
  have : bits a i 1 ≠ 1 := fun h1 => absurd (CueRel.le_log2_of_bit h1) (by omega)
  omega

theorem zeros_high {a : Nat} : ∀ {i n : Nat}, a.log2 < i → zeros a i n = none
  | _, 0, _ => rfl
  | i, n + 1, h => by
    simp [zeros, bits_high h, zeros_high (a := a) (i := i + 1) (n := n) (by omega)]

theorem zeros_atom_zero : ∀ (i n : Nat), zeros 0 i n = none
  | _, 0 => rfl
  | i, n + 1 => by
    have : bits 0 i 1 = 0 := by simp [bits]
    simp [zeros, this, zeros_atom_zero (i + 1) n]

/-- `(met 0 a)` is `a.log2 + 1` for `a > 0`. -/
theorem metF_zero_log2 : ∀ (a : Nat), 0 < a → metF 0 a = a.log2 + 1 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha
    rw [metF_pos 0 a ha]
    have h2 : 2 ^ (2 ^ 0) = 2 := by decide
    rw [h2]
    by_cases h1 : a = 1
    · subst h1; simp [metF_zero, show Nat.log2 1 = 0 from Nat.log2_two_pow (n := 0)]
    · have hpos : 0 < a / 2 := by omega
      rw [ih (a / 2) (by omega) hpos]
      have hne : a ≠ 0 := by omega
      have hne2 : a / 2 ≠ 0 := by omega
      have hl1 : 2 ^ (a / 2).log2 ≤ a / 2 := (Nat.le_log2 hne2).1 (Nat.le_refl _)
      have hl2 : a / 2 < 2 ^ ((a / 2).log2 + 1) := (Nat.log2_lt hne2).1 (Nat.lt_succ_self _)
      have e1 : (a / 2).log2 + 1 ≤ a.log2 := by
        apply (Nat.le_log2 hne).2
        rw [Nat.pow_succ]; omega
      have e2 : a.log2 < (a / 2).log2 + 2 := by
        apply (Nat.log2_lt hne).2
        rw [Nat.pow_succ, Nat.pow_succ] at *; omega
      omega

/-- `zeros` of `rub` looks at the bits that `+rub` looks at. -/
theorem zeros_met (a i : Nat) : zeros a i (metF 0 a + 1) = zeros a i (a.log2 + 2) := by
  by_cases ha : a = 0
  · subst ha; simp [zeros_atom_zero]
  · rw [metF_zero_log2 a (by omega)]

/-! ## The trap -/

/-- The trap of `+rub` with counter `k`, `m` from `+met`, in the gate whose
sample is `[i a]`. -/
theorem rub_loop (bat t : Noun) (ht : GthIn t ∧ AddIn t) (hcut : CutIn (C bat t))
    (i a m : Nat) : ∀ n k, k + n = m + 1 →
      nock (C rubTrap (C (C (A k) (A m)) (C rubBat (C (C (A i) (A a)) (C bat t))))) rubTrap
        = (zeros a (i + k) n).map fun z => A (k + z) := by
  have hgth := gth_gate t ht.1.2
  have hadd := add_gate t ht.2.2
  have hcg := cut_gate (C bat t) hcut.2
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = m + 1 := by omega
    nock_open rubTrap
    simp [nock_exec, ht.1.1, gth_arm, hgth, zeros]
  | succ n ih =>
    intro k hk
    have hlt : ¬ m < k := by omega
    nock_open rubTrap
    simp only [nock_exec, ht.1.1, ht.2.1, hcut.1, gth_arm, add_arm, cut_arm, hgth, hadd, hcg,
      cut_bits, hlt, decide_false, Noun.atom.injEq]
    have h2 := bits_one_lt a (i + k)
    by_cases hb : bits a (i + k) 1 = 0
    · rw [ite_eq_left (show 0 = bits a (i + k) 1 by omega)]
      simp only [nock_exec]
      rw [ih (k + 1) (by omega)]
      have e : i + (k + 1) = i + k + 1 := by omega
      have hz : zeros a (i + k) (n + 1) = (zeros a (i + k + 1) n).map (· + 1) := by
        simp [zeros, hb]
      rw [hz, e, Option.map_map]
      congr 1
      funext z
      simp only [Function.comp_apply]
      rw [show k + (z + 1) = k + 1 + z by omega]
    · have hb1 : bits a (i + k) 1 = 1 := by omega
      rw [ite_eq_right (show ¬ 0 = bits a (i + k) 1 by omega)]
      simp [nock_exec, hb1, zeros]

/-! ## The gate -/

/-- Slamming the `+rub` gate on `[i a]`: `rub a i`, or a crash where `rub`
has no result. -/
theorem rub_gate (c : Noun) (hc : RubIn c) (i a : Nat) :
    nock (C rubBat (C (C (A i) (A a)) c)) rubBat = (rub a i).map fun pq => C (A pq.1) (A pq.2) := by
  obtain ⟨hmet, hcut, hbex, hb⟩ := hc
  obtain ⟨bat, t, rfl, ht⟩ := hb.elim
  have hloop := rub_loop bat t ht hcut i a (metF 0 a) (metF 0 a + 1) 0 (by omega)
  simp only [Nat.add_zero, Nat.zero_add, zeros_met] at hloop
  have hmg := met_gate (C bat t) hmet.2
  have hadd := add_gate t ht.2.2
  have hcg := cut_gate (C bat t) hcut.2
  have hbx := bex_gate (C bat t) hbex.2
  unfold rub
  nock_open rubBat
  cases hz : zeros a i (a.log2 + 2) with
  | none =>
    simp [nock_exec, hmet.1, met_arm, hmg, hloop, hz]
  | some z =>
    cases z with
    | zero =>
      simp [nock_exec, hmet.1, met_arm, hmg, hloop, hz]
    | succ z =>
      simp [nock_exec, hmet.1, met_arm, hmg, hloop, hz, ht.2.1, ht.2.2, hcut.1, hbex.1,
        add_arm, cut_arm, bex_arm, dec_arm, hadd, hcg, hbx]
      have e : i + (z + 1 + 1) = i + (z + 1) + 1 := by omega
      simp [e, bits, Nat.shiftRight_eq_div_pow]

end Hoon
end Formalization

end
