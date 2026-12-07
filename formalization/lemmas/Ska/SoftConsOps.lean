import lemmas.Ska.CoerceSoft
import lemmas.Ska.RawInvBase

/-!
# The ops of `+soft-cons` (track O49g)

`+soft-cons` (line 5665, `Comp.softConsM`) builds a callee's subject from `tom`, a need and a sock.
**`softConsM_ops`** is the one recursion over it: only `re` moves; its ops read first only registers
of the need or of `tom`; they define only fresh registers; the register it answers is `tom`'s at the
axis, the need's root register (`NRoot`), or one the ops define.  No bound on the need's registers
is asked.  `softConsM_regs` (`Ska/DefFirstRunSoft.lean`) is its instance; W28i's `softConsM_reg`
(`Ska/SoftDonePreOf.lean`) is one too (its `NRoot` and `mem_of_lookup` are the ones here).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map]

/-- **The root register of a need** (track W28i): of `this r` and `both r _ _`, `r`. -/
def NRoot : Need → Nat → Prop
  | Need.this r, x => x = r
  | Need.both r _ _, x => x = r
  | _, _ => False

theorem nmem_of_nroot : ∀ {n : Need} {x : Nat}, NRoot n x → NMem n x
  | Need.this _, _, h => h
  | Need.both _ _ _, _, h => Or.inl h
  | Need.none, _, h => h.elim
  | Need.pair _ _, _, h => h.elim

theorem mem_of_lookup {tom : List (Nat × Nat)} {a b : Nat} (h : tom.lookup a = some b) : (a, b) ∈ tom := by
  obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.mp h
  rw [e]; exact List.mem_append_right _ List.mem_cons_self

/-- **The ops of `+soft-cons`** (track O49g): only `re` moves; the ops read first only registers of
the need or of `tom`, define only fresh registers; the answer is `tom`'s register at the axis, the
need's root register, or defined by the ops. -/
theorem softConsM_ops (tom : List (Nat × Nat)) : ∀ (ned : Need) (axe : Nat) (k : Sock) (g g' : Comp.Gen Map)
    (ops : List Pole) (rub : Nat),
    (softConsM tom ned axe k : CM Map (List Pole × Nat)) g = some ((ops, rub), g') →
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ (∀ y, OpsRF ops y → NMem ned y ∨ ∃ p ∈ tom, y = p.2) ∧
    (∀ y ∈ defsOf ops, g.re ≤ y ∧ y < g'.re) ∧
    (tom.lookup axe = some rub ∨ NRoot ned rub ∨ rub ∈ defsOf ops)
  | ned, axe, k, g, g', ops, rub, h => by
    unfold softConsM at h
    rcases hl : tom.lookup axe with _ | r <;> simp only [hl] at h
    rotate_left
    · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨by cases g; rfl, Nat.le_refl _, fun _ h => h.elim, fun y hy => by simp [defsOf] at hy,
        Or.inl rfl⟩
    cases ned with
    | this r =>
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨by cases g; rfl, Nat.le_refl _, fun _ h => h.elim, fun y hy => by simp [defsOf] at hy,
        Or.inr (Or.inl rfl)⟩
    | both r a b =>
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨by cases g; rfl, Nat.le_refl _, fun _ h => h.elim, fun y hy => by simp [defsOf] at hy,
        Or.inr (Or.inl rfl)⟩
    | none =>
      obtain ⟨r, g1, e1, h⟩ := bind_some h
      simp only [re_apply, Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      cases k with
      | void => cases h
      | mk c d =>
        simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        refine ⟨rfl, Nat.le_succ _, fun y h => ?_, fun y hy => ?_, Or.inr (Or.inr (by simp [defsOf, aliasDst]))⟩
        · simp [OpsRF, aliasReads, aliasDst, Opt.poleRegs] at h
        · simp [defsOf, aliasDst] at hy; subst hy; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
    | pair a b =>
      obtain ⟨⟨oh, rh⟩, g1, e1, h⟩ := bind_some h
      obtain ⟨⟨ot, rt⟩, g2, e2, h⟩ := bind_some h
      obtain ⟨r, g3, e3, h⟩ := bind_some h
      simp only [re_apply, Option.some.injEq, Prod.mk.injEq] at e3
      obtain ⟨rfl, rfl⟩ := e3
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      obtain ⟨s1, l1, r1, d1, o1⟩ := softConsM_ops tom a _ _ g g1 oh rh e1
      obtain ⟨s2, l2, r2, d2, o2⟩ := softConsM_ops tom b _ _ g1 g2 ot rt e2
      have hdc : defsOf [Pole.con rh rt g2.re] = [g2.re] := rfl
      have side : ∀ {n : Need} {x : Nat} {o : List Pole} {ax : Nat}, x ∉ defsOf o →
          (tom.lookup ax = some x ∨ NRoot n x ∨ x ∈ defsOf o) → NMem n x ∨ ∃ p ∈ tom, x = p.2 :=
        fun hn h => by
          rcases h with h | h | h
          · exact Or.inr ⟨_, mem_of_lookup h, rfl⟩
          · exact Or.inl (nmem_of_nroot h)
          · exact absurd h hn
      refine ⟨by rw [s2, s1], by dsimp only; omega, fun y hy => ?_, fun y hy => ?_,
        Or.inr (Or.inr (by simp [defsOf_append, hdc]))⟩
      · rcases opsRF_append.mp hy with hy | ⟨n2, hy⟩
        · rcases opsRF_append.mp hy with hy | ⟨-, hy⟩
          · exact (r1 y hy).imp_left Or.inl
          · exact (r2 y hy).imp_left Or.inr
        · rw [defsOf_append, List.mem_append, not_or] at n2
          have hy' : y = rh ∨ y = rt := by
            by_cases e1 : rh = g2.re <;> by_cases e2 : rt = g2.re <;>
              simp [OpsRF, aliasReads, aliasDst, Opt.poleRegs, e1, e2] at hy <;> omega
          rcases hy' with rfl | rfl
          · exact (side n2.1 o1).imp_left Or.inl
          · exact (side n2.2 o2).imp_left Or.inr
      · simp only [defsOf_append, hdc, List.mem_append, List.mem_singleton] at hy
        rcases hy with (hy | hy) | rfl
        · have := d1 y hy; dsimp only; omega
        · have := d2 y hy; dsimp only; omega
        · exact ⟨by omega, Nat.lt_succ_self _⟩

/-- **A register an op of `A` mentions** (track O49h) is read first by `A` or defined by `A`: the
`BlobIn` of a block whose ops are `softConsM_ops`'s. -/
theorem opsRF_or_defsOf : ∀ (A : List Pole) {op : Pole} {y : Nat}, op ∈ A → y ∈ Comp.poleRegs op →
    OpsRF A y ∨ y ∈ defsOf A
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | a :: A, op, y, h, hy => by
    by_cases ed : aliasDst a = some y
    · exact Or.inr (mem_defsOf.mpr ⟨a, List.mem_cons_self, ed⟩)
    rcases List.mem_cons.mp h with rfl | h
    · have e0 : Comp.poleRegs op = Opt.poleRegs op := by cases op <;> rfl
      rw [e0] at hy
      refine Or.inl (Or.inl ?_)
      unfold aliasReads
      cases hd : aliasDst op with
      | none => exact hy
      | some d => exact (List.mem_erase_of_ne fun e => ed (by rw [e]; exact hd)).mpr hy
    · rcases opsRF_or_defsOf A h hy with r | d
      · exact Or.inl (Or.inr ⟨ed, r⟩)
      · obtain ⟨op', h', e'⟩ := mem_defsOf.mp d
        exact Or.inr (mem_defsOf.mpr ⟨op', List.mem_cons_of_mem _ h', e'⟩)

#check @NRoot
#check @opsRF_or_defsOf
#check @nmem_of_nroot
#check @mem_of_lookup
#check @softConsM_ops

end Raw
end SkaModel
end Formalization
