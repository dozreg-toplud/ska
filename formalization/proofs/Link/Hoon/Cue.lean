module

public import proofs.Link.Hoon.CueRub
public import proofs.Link.Hoon.PutBy
public import proofs.Link.Hoon.Maps
public import proofs.Link.Hoon.Units
import all proofs.generated.Pill.Arm.By
/-!
`+cue` of the pill's `hoon.hoon` (`s15/cue`, the nouns `cueGateArm`, `cueBat`,
`cueTrap` of `proofs/generated/Pill/Cuts.lean`) computes `cue` of `core/Cue.lean`:

    nock (C cueBat (C (A j) c)) cueBat = cue j                        (`cue_gate`)

an equation of options: where `cue` has no result, the Nock crashes.  The
trap keeps `m=(map @ *)`, a treap; `cueAt` keeps a chain of closures.
`MapRep mug M m` says that they hold the same values under every atom key, and
`+put:by` and `+get:by` keep it (`mapRep_put`, `get_gate`).

The trap has no fuel, `cueAt` has `j.log2 + 2`.  A trap at bit `b` with
`j.log2 + 2 ≤ fuel + b` runs as `cueAt j fuel b` (`cue_trap`, by induction on
the fuel): a cell moves `b` up by 2 for 1 fuel, and where the fuel ends,
`b > j.log2`, so the bit at `b` is a zero (an atom) and `+rub` finds no one bit
above it and crashes, as `rub` has no result.
-/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock Pill

/-- What `+cue` reads from its context: `+rub` and what it reads, `+need`,
`+by` with what `+put:by` and `+get:by` read. -/
abbrev CueIn (mug : Noun → Nat) (c : Noun) : Prop :=
  RubIn c ∧ slot? armtab.«s15/rub».cax c = some rubGateArm ∧ NeedIn c ∧
    slot? by.axis c = some by.arm ∧ SomeIn c ∧ GorIn mug c ∧ MorIn mug c

@[nock_exec] theorem cue_arm (c : Noun) :
    nock c cueGateArm = some (C cueBat (C (A 0) c)) := by
  nock_open cueGateArm; simp only [nock_exec]

/-! ## The table -/

/-- The treap `M` holds what the table `m` of `cueAt` holds, under atom keys. -/
def MapRep (mug : Noun → Nat) (M : Noun) (m : Nat → Option Noun) : Prop :=
  IsMap mug M ∧ ∀ k v, Get M (A k) v ↔ m k = some v

theorem mapRep_nil (mug : Noun → Nat) : MapRep mug (A 0) (fun _ => none) :=
  ⟨IsMap.nil, fun _ _ => by simp [Get_atom]⟩

theorem mapRep_put {mug : Noun → Nat} {M M' : Noun} {m : Nat → Option Noun} {b : Nat} {w : Noun}
    (hM : MapRep mug M m) (hmap : IsMap mug M')
    (hget : ∀ k' v', Get M' k' v' ↔ (k' = A b ∧ v' = w) ∨ (k' ≠ A b ∧ Get M k' v')) :
    MapRep mug M' (put m b w) := by
  refine ⟨hmap, fun k v => ?_⟩
  rw [hget, hM.2]
  by_cases hk : k = b
  · subst hk; simp [put, eq_comm]
  · simp [put, hk]

/-- The product `o` of the trap against the result `r` of `cueAt`: both
crash, or both end with the same bit count and noun, and tables that agree. -/
def TrapRes (mug : Noun → Nat) : Option (Nat × Noun × (Nat → Option Noun)) → Option Noun → Prop
  | none, o => o = none
  | some (p, q, m'), o => ∃ M', MapRep mug M' m' ∧ o = some (C (A p) (C q M'))

/-! ## The trap -/

/-- The trap of `+cue` at bit `b` with table `M`, in the gate whose sample is
`j`, runs as `cueAt j fuel b` when the fuel reaches past the bits of `j`. -/
theorem cue_trap {mug : Noun → Nat} (bat t : Noun) (hc : CueIn mug (C bat t)) (j : Nat) :
    ∀ fuel b m M, MapRep mug M m → j.log2 + 2 ≤ fuel + b →
      TrapRes mug (cueAt j fuel b m)
        (nock (C cueTrap (C M (C (A b) (C cueBat (C (A j) (C bat t)))))) cueTrap) := by
  obtain ⟨hrub, hra, hneed, hby, hsome, hgor, hmor⟩ := hc
  have hrg := rub_gate (C bat t) hrub
  have ht : GthIn t ∧ AddIn t := hrub.2.2.2
  have hadd := add_gate t ht.2.2
  have hcg := cut_gate (C bat t) hrub.2.1.2
  have hcut := hrub.2.1.1
  intro fuel
  induction fuel with
  | zero =>
    intro b m M hM hf
    have hb0 : bits j b 1 = 0 := bits_high (by omega)
    have hr : rub j (b + 1) = none := by
      unfold rub; rw [zeros_high (by omega)]
    show nock _ _ = none
    nock_open cueTrap
    simp only [nock_exec, hcut, cut_arm, hcg, cut_bits, hb0, ite_true, hra,
      rub_arm, hrg, hr]
    rfl
  | succ fuel ih =>
    intro b m M hM hf
    have h2 := bits_one_lt j b
    by_cases hb0 : bits j b 1 = 0
    · -- an atom
      cases hr : rub j (b + 1) with
      | none =>
        simp only [TrapRes, cueAt, hb0, hr, ite_true]
        nock_open cueTrap
        simp only [nock_exec, hcut, cut_arm, hcg, cut_bits, hb0, ite_true, hra,
          rub_arm, hrg, hr]
        rfl
      | some pq =>
        obtain ⟨p, q⟩ := pq
        obtain ⟨M', hev, hmap, hget⟩ := put_by (C bat t) ⟨hgor, hmor⟩ M (A b) (A q) hM.1
        have hput := nock_of_eval hev
        simp only [TrapRes, cueAt, hb0, hr, ite_true]
        refine ⟨M', mapRep_put hM hmap hget, ?_⟩
        nock_open cueTrap
        simp only [nock_exec, hcut, cut_arm, hcg, cut_bits, hb0, ite_true, hra,
          rub_arm, hrg, hr, Option.map_some, hby, by_arm, put_arm, hput]
        done
    · have hb1 : bits j b 1 = 1 := by omega
      have hn0 : (bits j b 1 = 0) = False := by simp [hb1]
      have z1 : ((0 : Nat) = 1) = False := by simp
      have e2 : b + 2 = 2 + b := Nat.add_comm b 2
      have h3 := bits_one_lt j (b + 1)
      by_cases hc0 : bits j (b + 1) 1 = 0
      · -- a cell: its head at `2 + b`, then its tail
        simp only [TrapRes, cueAt, hn0, hc0, ite_true, ite_false, e2]
        have hu := ih (2 + b) m M hM (by omega)
        cases hu' : cueAt j fuel (2 + b) m with
        | none =>
          simp only [hu', TrapRes] at hu
          simp only [TrapRes]
          nock_open cueTrap
          simp only [nock_exec, hcut, cut_arm, hcg, cut_bits, hb1, hc0, z1, Noun.atom.injEq, ite_true,
            ite_false, ht.2.1, add_arm, hadd, hu]
        | some r =>
          obtain ⟨pu, hd, mu⟩ := r
          simp only [hu', TrapRes] at hu
          obtain ⟨Mu, hMu, hou⟩ := hu
          have hv := ih (pu + (2 + b)) mu Mu hMu (by omega)
          simp only [show 2 + b + pu = pu + (2 + b) by omega]
          cases hv' : cueAt j fuel (pu + (2 + b)) mu with
          | none =>
            simp only [hv', TrapRes] at hv
            simp only [TrapRes]
            nock_open cueTrap
            simp only [nock_exec, hcut, cut_arm, hcg, cut_bits, hb1, hc0, z1, Noun.atom.injEq, ite_true,
              ite_false, ht.2.1, add_arm, hadd, hou, hv]
          | some r =>
            obtain ⟨pv, tl, mv⟩ := r
            simp only [hv', TrapRes] at hv
            obtain ⟨Mv, hMv, hov⟩ := hv
            obtain ⟨M', hev, hmap, hget⟩ :=
              put_by (C bat t) ⟨hgor, hmor⟩ Mv (A b) (C hd tl) hMv.1
            have hput := nock_of_eval hev
            simp only [TrapRes]
            refine ⟨M', mapRep_put hMv hmap hget, ?_⟩
            nock_open cueTrap
            simp only [nock_exec, hcut, cut_arm, hcg, cut_bits, hb1, hc0, z1, Noun.atom.injEq, ite_true,
              ite_false, ht.2.1, add_arm, hadd, hou, hov, hby, by_arm, put_arm, hput]
            rw [Nat.add_assoc]
      · -- a reference back to the noun at bit `q`
        have hc1 : bits j (b + 1) 1 = 1 := by omega
        have hn1 : (bits j (b + 1) 1 = 0) = False := by simp [hc1]
        simp only [TrapRes, cueAt, hn0, hn1, ite_false, e2]
        cases hr : rub j (2 + b) with
        | none =>
          simp only [TrapRes]
          nock_open cueTrap
          simp only [nock_exec, hcut, cut_arm, hcg, cut_bits, hb1, hc1, z1, Noun.atom.injEq, ite_true,
            ite_false, ht.2.1, add_arm, hadd, hra, rub_arm, hrg, hr]
          rfl
        | some pq =>
          obtain ⟨p, q⟩ := pq
          simp only [TrapRes]
          cases hg : m q with
          | none =>
            simp only [TrapRes]
            have hgn := get_gate (C bat t) ⟨hsome, hgor⟩ (A q) M (A 0)
              (getF_none hM.1 fun v hv => by rw [(hM.2 q v).1 hv] at hg; cases hg)
            nock_open cueTrap
            simp only [nock_exec, hcut, cut_arm, hcg, cut_bits, hb1, hc1, z1, Noun.atom.injEq, ite_true,
              ite_false, ht.2.1, add_arm, hadd, hra, rub_arm, hrg, hr, Option.map_some, hby, by_arm,
              get_arm, hgn, hneed, need_arm, need_gate_nil]
          | some v =>
            have hgs := get_gate (C bat t) ⟨hsome, hgor⟩ (A q) M (C (A 0) v)
              (getF_some hM.1 ((hM.2 q v).2 hg))
            simp only [TrapRes]
            refine ⟨M, hM, ?_⟩
            nock_open cueTrap
            simp only [nock_exec, hcut, cut_arm, hcg, cut_bits, hb1, hc1, z1, Noun.atom.injEq, ite_true,
              ite_false, ht.2.1, add_arm, hadd, hra, rub_arm, hrg, hr, Option.map_some, hby, by_arm,
              get_arm, hgs, hneed, need_arm, need_gate]

/-! ## The gate -/

/-- Slamming the `+cue` gate on an atom `j`: `cue j`, or a crash where `cue`
has no result. -/
theorem cue_gate {mug : Noun → Nat} (c : Noun) (hc : CueIn mug c) (j : Nat) :
    nock (C cueBat (C (A j) c)) cueBat = cue j := by
  obtain ⟨bat, t, rfl, -⟩ := hc.1.2.2.2.elim
  have h := cue_trap bat t hc j (j.log2 + 2) 0 (fun _ => none) (A 0) (mapRep_nil mug) (by omega)
  unfold cue
  nock_open cueBat
  cases hr : cueAt j (j.log2 + 2) 0 (fun _ => none) with
  | none =>
    simp only [hr, TrapRes] at h
    simp [nock_exec, h]
  | some r =>
    obtain ⟨p, q, m'⟩ := r
    simp only [hr, TrapRes] at h
    obtain ⟨M', -, h⟩ := h
    simp [nock_exec, h]

end Hoon
end Formalization

end
