import lemmas.Ska.OptDead
import lemmas.Total.OptCarry.OptMiddleSim

/-! CARRIED (track TOT, run eighteen, `carry18.py`) from `lemmas/Ska/OptDeadSim.lean`, which does not build on
this head by its imports only.  The text is the old one; the declarations that the totality of `+optimize`
does not use are cut, the namespace is mapped under `TotOpt`, the imports are mapped. -/
/-!
# `+remove-dead-code` keeps the code

`deadF`: the inner `|-` of `+remove-dead-code` read forward (`deadBody_rev`:
the loop over the reversed body is `deadF` of the body).  `deadF l S` is the
body kept and the set `saw` after the walk of `l` from its end, starting from
`S`: an op is dropped exactly when `+get-reg-safe-assignment` names a register
that no later kept op, end or later block mentions.

The walk over `(flop topo)` (`dead_walk`): there is a set `Sf o` for every
block `o` of `topo` (the `saw` at its start: `+get-regs` of its end and all
that was walked before) such that the block after is the block before with the
body `(deadF body (Sf o)).1`, the end's registers lie in `Sf o`, and for every
jump to `t` the set `(deadF body_t (Sf t)).2` lies in `Sf o`: `t` comes later
in `topo` (`TopoOK`), so it was walked before `o`, and `saw` only grows.

The simulation (`DeadI`): the same label, arguments, trace and state, the
same block but for the body, which after is `deadF` of the body before, and
registers that agree on what is live (`(deadF body (Sf lab)).2` off the
parameters still to pass, and the registers the pending arguments name).  A
step before is a step after or, for a dropped op, no step: the dropped op
writes only its register, which is not live (`safe_frame`).  Backward, the code
before first runs the dropped ops at its head, which do not crash by
`LocalOK` (`dead_norm`), and then matches the step after.

**`dead_keeps`**: `+remove-dead-code` on `(flop topo)` keeps the code
(`Keeps`) when `topo` meets `TopoOK`; `deadKeeps` is the statement
`DeadKeeps`.  `LocalOK` is used for the dropped ops; `ReadsOK` and `ArgsOK`
only to be kept.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace TotOpt
namespace Opt
open Formalization.SkaModel.Opt

open Nock Path

variable {Map : Type → Type} [HoonMap Map]

/-! ## The body, forward -/

/-- The inner loop of `+remove-dead-code`, read forward: the body kept and
the final `saw`. -/
def deadF : List Pole → List Nat → List Pole × List Nat
  | [], S => ([], S)
  | p :: rest, S =>
    match safeAssign p with
    | some d =>
      if d ∈ (deadF rest S).2 then (p :: (deadF rest S).1, poleRegs p ++ (deadF rest S).2) else deadF rest S
    | none => (p :: (deadF rest S).1, poleRegs p ++ (deadF rest S).2)

theorem deadBody_append : ∀ (l1 l2 nb : List Pole) (S : List Nat),
    deadBody (l1 ++ l2) nb S = deadBody l2 (deadBody l1 nb S).1 (deadBody l1 nb S).2
  | [], _, _, _ => rfl
  | op :: l1, l2, nb, S => by
    simp only [List.cons_append, deadBody]
    cases safeAssign op with
    | some d =>
      simp only
      by_cases hd : d ∈ S
      · simp only [hd, if_true]; exact deadBody_append l1 l2 _ _
      · simp only [hd, if_false]; exact deadBody_append l1 l2 _ _
    | none => exact deadBody_append l1 l2 _ _

/-- **The loop over the reversed body is `deadF`.** -/
theorem deadBody_rev : ∀ (l nb : List Pole) (S : List Nat),
    deadBody l.reverse nb S = ((deadF l S).1 ++ nb, (deadF l S).2)
  | [], nb, S => by simp [deadBody, deadF]
  | p :: rest, nb, S => by
    rw [List.reverse_cons, deadBody_append, deadBody_rev rest nb S]
    simp only [deadBody, deadF]
    cases safeAssign p with
    | some d =>
      simp only
      by_cases hd : d ∈ (deadF rest S).2
      · simp [hd]
      · simp [hd]
    | none => simp

theorem deadF_sup : ∀ (l : List Pole) (S : List Nat), ∀ k ∈ S, k ∈ (deadF l S).2
  | [], S, k, hk => hk
  | p :: rest, S, k, hk => by
    have ih := deadF_sup rest S k hk
    simp only [deadF]
    cases safeAssign p with
    | some d =>
      simp only
      split
      · exact List.mem_append_right _ ih
      · exact ih
    | none => exact List.mem_append_right _ ih

/-- The head of `deadF`: kept, or dropped. -/
theorem deadF_cons (p : Pole) (rest : List Pole) (S : List Nat) :
    (deadF (p :: rest) S = (p :: (deadF rest S).1, poleRegs p ++ (deadF rest S).2)) ∨
      (∃ d, safeAssign p = some d ∧ d ∉ (deadF rest S).2 ∧ deadF (p :: rest) S = deadF rest S) := by
  simp only [deadF]
  cases h : safeAssign p with
  | some d =>
    simp only
    by_cases hd : d ∈ (deadF rest S).2
    · left; simp [hd]
    · right; exact ⟨d, rfl, hd, by simp [hd]⟩
  | none => left; rfl

/-! ## The walk over `(flop topo)` -/

theorem deadFold_spec (bl : Map Blob) : ∀ (l : List Nat) (acc r : Map Blob × List Nat), l.Nodup →
    l.foldlM (fun (acc : Map Blob × List Nat) o =>
      (HoonMap.get bl o).map fun b =>
        let r := deadBody b.body.reverse [] (finRegs b.fin ++ acc.2)
        (HoonMap.put acc.1 o { b with body := r.1 }, r.2)) acc = some r →
    ∃ Sf : Nat → List Nat,
      (∀ k ∈ l, ∃ b, HoonMap.get bl k = some b ∧
        HoonMap.get r.1 k = some { b with body := (deadF b.body (Sf k)).1 } ∧
        (∀ x ∈ finRegs b.fin, x ∈ Sf k) ∧ (∀ x ∈ acc.2, x ∈ Sf k) ∧ (∀ x ∈ (deadF b.body (Sf k)).2, x ∈ r.2)) ∧
      (∀ k, k ∉ l → HoonMap.get r.1 k = HoonMap.get acc.1 k) ∧
      (∀ x ∈ acc.2, x ∈ r.2) ∧
      (∀ (i j k1 k2 : Nat) (b1 : Blob), i < j → l[i]? = some k1 → l[j]? = some k2 → HoonMap.get bl k1 = some b1 →
        ∀ x ∈ (deadF b1.body (Sf k1)).2, x ∈ Sf k2)
  | [], acc, r, _, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨fun _ => [], fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl, fun _ h => h,
      fun i j _ _ _ _ hi _ => by simp at hi⟩
  | o :: l, acc, r, hn, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨acc1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h1
    have hn' := List.nodup_cons.mp hn
    obtain ⟨Sf1, A1, B1, D1, E1⟩ := deadFold_spec bl l _ r hn'.2 h
    simp only [deadBody_rev, List.append_nil] at A1 B1 D1 E1 ⊢
    let S0 := finRegs b.fin ++ acc.2
    refine ⟨fun k => if k = o then S0 else Sf1 k, fun k hk => ?_, fun k hk => ?_, fun x hx => ?_,
      fun i j k1 k2 b1 hij hi hj hb1 x hx => ?_⟩
    · rcases List.mem_cons.mp hk with rfl | hk
      · refine ⟨b, hb, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
        · rw [B1 k hn'.1]; simp [HoonMap.get_put, S0]
        · simp only [if_true]; exact List.mem_append_left _ hx
        · simp only [if_true]; exact List.mem_append_right _ hx
        · simp only [if_true] at hx; exact D1 x hx
      · have hko : k ≠ o := fun e => hn'.1 (e ▸ hk)
        obtain ⟨b', hb', i1, i2, i3, i4⟩ := A1 k hk
        refine ⟨b', hb', ?_, ?_, fun x hx => ?_, ?_⟩
        · simp only [hko, if_false]; exact i1
        · simp only [hko, if_false]; exact i2
        · simp only [hko, if_false]
          exact i3 x (deadF_sup b.body S0 x (List.mem_append_right _ hx))
        · simp only [hko, if_false]; exact i4
    · have hko : k ≠ o := fun e => hk (e ▸ List.mem_cons_self)
      rw [B1 k (fun h' => hk (List.mem_cons_of_mem _ h'))]
      simp [HoonMap.get_put, hko]
    · exact D1 x (deadF_sup b.body S0 x (List.mem_append_right _ hx))
    · cases j with
      | zero => omega
      | succ j' =>
        rw [List.getElem?_cons_succ] at hj
        have hk2 : k2 ∈ l := List.mem_iff_getElem?.mpr ⟨j', hj⟩
        have hk2o : k2 ≠ o := fun e => hn'.1 (e ▸ hk2)
        simp only [hk2o, if_false]
        cases i with
        | zero =>
          rw [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          rw [hb] at hb1; cases hb1
          simp only [if_true] at hx
          exact (A1 k2 hk2).choose_spec.2.2.2.1 x hx
        | succ i' =>
          rw [List.getElem?_cons_succ] at hi
          have hk1 : k1 ∈ l := List.mem_iff_getElem?.mpr ⟨i', hi⟩
          have hk1o : k1 ≠ o := fun e => hn'.1 (e ▸ hk1)
          simp only [hk1o, if_false] at hx
          exact E1 i' j' k1 k2 b1 (by omega) hi hj hb1 x hx

/-- What the walk gives: the block after at every label of `topo`, the
registers of its end in its set, and the live sets of its successors in it. -/
structure DeadW (bl bl' : Map Blob) (topo : List Nat) (Sf : Nat → List Nat) : Prop where
  ok : TopoOK bl topo
  blk : ∀ o ∈ topo, ∃ b, HoonMap.get bl o = some b ∧ HoonMap.get bl' o = some { b with body := (deadF b.body (Sf o)).1 } ∧
    ∀ x ∈ finRegs b.fin, x ∈ Sf o
  jmp : ∀ o b j bt, o ∈ topo → HoonMap.get bl o = some b → j ∈ getJmps b.fin → HoonMap.get bl j.there = some bt →
    ∀ x ∈ (deadF bt.body (Sf j.there)).2, x ∈ Sf o

/-! ## The dropped ops -/

section
variable {σ : Type}

end

/-! ## The simulation -/

section Sim
variable {σ : Type} {lib : Lib} {O : Oracle σ} {gul : Noun} {c c' : Straight Map} {topo : List Nat}
  {Sf : Nat → List Nat}

variable (DW : DeadW c.blocks c'.blocks topo Sf)
include DW

end Sim

end Opt
end TotOpt
end SkaModel
end Formalization
