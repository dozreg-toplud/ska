import lemmas.Ska.RawInvOutMain

/-!
# Raw `+comp` output: the prologue of the final pass

README Gaps 14.  The ops that the final pass puts in front of the run's
entry: `+kern-need` (`kernLoop_raw`, through `kernBoth_raw`) takes the noun
in one register apart into the registers of a need, defining each of them
once and fresh ones, and reads first only that register; `+sure-loop`
(`raw_sureLoop`) does it from the input need's registers into the target
need's, and reads first only input registers.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- What the ops `A` of `+kern-need` from register `r` into `tgt` are. -/
structure KR (tgt : Need) (r : Nat) (g g' : Comp.Gen Map) (A : List Pole) : Prop where
  gen : g' = { g with re := g'.re }
  le : g.re ≤ g'.re
  nd : (defsOf A).Nodup
  defs : ∀ y ∈ defsOf A, NMem tgt y ∨ (g.re ≤ y ∧ y < g'.re)
  cov : ∀ y, NMem tgt y → y ∈ defsOf A
  rf : ∀ y, OpsRF A y → y = r
  tr : ∀ op ∈ A, trOp op = false
  regs : RegsIn (· < g'.re) A
  nsrc : r ∉ defsOf A

theorem opsRF_mov_cons {s d y : Nat} {A : List Pole} (h : OpsRF (Pole.mov s d :: A) y) :
    y = s ∨ (y ≠ d ∧ OpsRF A y) := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (reads_mov.mp h)
  · exact Or.inr ⟨fun e => h1 (by simp [aliasDst, e]), h2⟩

/-- A part behind its `%hed` or `%tal`: reads first only the source `d` of
the step, which the ops before wrote. -/
theorem opsRF_part {d x y : Nat} {B : List Pole} {mk : Nat → Nat → Pole} (hmk : ∀ z, z ∈ aliasReads (mk d x) ↔ z = d)
    (hdst : aliasDst (mk d x) = some x) (hB : ∀ z, OpsRF B z → z = x)
    (h : OpsRF (if B = [] then [] else mk d x :: B) y) : y = d := by
  split at h
  · exact h.elim
  · rcases h with h | ⟨h1, h2⟩
    · exact (hmk y).mp h
    · exact absurd (hB y h2) (fun e => h1 (by rw [hdst, e]))

theorem defsOf_part {d x : Nat} {B : List Pole} {mk : Nat → Nat → Pole} (hdst : aliasDst (mk d x) = some x) {y : Nat} :
    y ∈ defsOf (if B = [] then [] else mk d x :: B) ↔ B ≠ [] ∧ (y = x ∨ y ∈ defsOf B) := by
  split
  · rename_i hb; simp [defsOf, hb]
  · rename_i hb; simp [defsOf_cons, hdst, hb, eq_comm]

/-- **The case `%both` of the loop of `+kern-need`.** -/
theorem kernBoth_raw {r d : Nat} {kh kt : Nat → List Pole → CM Map (List Pole)} {h t : Need}
    {acc ops : List Pole} {g g' : Comp.Gen Map}
    (Kh : ∀ x acc g g' ops, kh x acc g = some (ops, g') → x < g.re → ¬ NMem h x → NB g.re h →
      ∃ A, ops = A ++ acc ∧ KR h x g g' A)
    (Kt : ∀ x acc g g' ops, kt x acc g = some (ops, g') → x < g.re → ¬ NMem t x → NB g.re t →
      ∃ A, ops = A ++ acc ∧ KR t x g g' A)
    (ap : ∀ y, NMem h y → ¬ NMem t y) (ndh : ¬ NMem h d) (ndt : ¬ NMem t d) (bh : NB g.re h) (bt : NB g.re t)
    (hd : d < g.re) (hr : r < g.re) (hrh : ¬ NMem h r) (hrt : ¬ NMem t r)
    (hk : kernBoth r d kh kt acc g = some (ops, g')) :
    ∃ A, ops = A ++ acc ∧ KR (Need.both d h t) r g g' A := by
  simp only [kernBoth] at hk
  obtain ⟨rt, g1, h1, hk⟩ := bind_some hk
  rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨ops1, g2, h2, hk⟩ := bind_some hk
  obtain ⟨At, eAt, Kt'⟩ := Kt _ _ _ _ _ h2 (by simp) (fun e => by have := bt _ e; simp at this) (bt.mono (by simp))
  obtain ⟨rh, g3, h3, hk⟩ := bind_some hk
  rw [re_apply] at h3; simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨ops3, g4, h4, hk⟩ := bind_some hk
  have l2 := Kt'.le
  simp only at l2
  have hrt' : ¬ NMem h g2.re := fun e => by have := bh _ e; omega
  obtain ⟨Ah, eAh, Kh'⟩ := Kh _ _ _ _ _ h4 (by simp) hrt' (bh.mono (by simp; omega))
  have l4 := Kh'.le
  simp only at l4
  by_cases hrd : r = d
  · simp [hrd] at hk; cases hk
  simp only [hrd, if_false, pure_apply, Option.some.injEq, Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  -- the shape
  have eT : (if ops1 ≠ acc then Pole.tal d g.re :: ops1 else ops1) =
      (if At = [] then [] else Pole.tal d g.re :: At) ++ acc := by
    rw [eAt]; by_cases e : At = [] <;> simp [e, app_eq_self]
  rw [eT] at eAh
  have eH : (if ops3 ≠ (if At = [] then [] else Pole.tal d g.re :: At) ++ acc then Pole.hed d g2.re :: ops3 else ops3) =
      (if Ah = [] then [] else Pole.hed d g2.re :: Ah) ++ ((if At = [] then [] else Pole.tal d g.re :: At) ++ acc) := by
    rw [eAh]; by_cases e : Ah = [] <;> simp [e, app_eq_self]
  rw [eT, eH]
  refine ⟨Pole.mov r d :: Pole.cel d :: ((if Ah = [] then [] else Pole.hed d g2.re :: Ah) ++
    (if At = [] then [] else Pole.tal d g.re :: At)), by simp, ?_⟩
  have g4e : g4 = { g with re := g4.re } := by
    rw [Kh'.gen, Kt'.gen]
  have dT : ∀ y, y ∈ defsOf (if At = [] then [] else Pole.tal d g.re :: At) →
      NMem t y ∨ (g.re ≤ y ∧ y < g2.re) := fun y hy => by
    rcases (defsOf_part (mk := Pole.tal) rfl).mp hy with ⟨-, e | e⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · rcases Kt'.defs y e with e' | e'
      · exact Or.inl e'
      · exact Or.inr ⟨by simp at e'; omega, e'.2⟩
  have dH : ∀ y, y ∈ defsOf (if Ah = [] then [] else Pole.hed d g2.re :: Ah) →
      NMem h y ∨ (g2.re ≤ y ∧ y < g4.re) := fun y hy => by
    rcases (defsOf_part (mk := Pole.hed) rfl).mp hy with ⟨-, e | e⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · rcases Kh'.defs y e with e' | e'
      · exact Or.inl e'
      · exact Or.inr ⟨by simp at e'; omega, e'.2⟩
  have ndT : (defsOf (if At = [] then [] else Pole.tal d g.re :: At)).Nodup := by
    split
    · simp [defsOf]
    · rw [defsOf_cons]; simp only [aliasDst, Option.toList_some, List.singleton_append]
      exact List.nodup_cons.mpr ⟨Kt'.nsrc, Kt'.nd⟩
  have ndH : (defsOf (if Ah = [] then [] else Pole.hed d g2.re :: Ah)).Nodup := by
    split
    · simp [defsOf]
    · rw [defsOf_cons]; simp only [aliasDst, Option.toList_some, List.singleton_append]
      exact List.nodup_cons.mpr ⟨Kh'.nsrc, Kh'.nd⟩
  refine ⟨g4e, by omega, ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun op hop => ?_, ?_, ?_⟩
  · simp only [defsOf_cons, aliasDst, Option.toList_some, Option.toList_none, List.nil_append, defsOf_append,
      List.singleton_append]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_append.mpr ⟨ndH, ndT, fun a ha c hc e => ?_⟩⟩
    · rcases List.mem_append.mp hm with hm | hm
      · rcases dH d hm with e | e
        · exact ndh e
        · omega
      · rcases dT d hm with e | e
        · exact ndt e
        · omega
    · subst e
      rcases dH a ha with e1 | e1 <;> rcases dT a hc with e2 | e2
      · exact ap a e1 e2
      · have := bh a e1; omega
      · have := bt a e2; omega
      · omega
  · simp only [defsOf_cons, aliasDst, Option.toList_some, Option.toList_none, List.nil_append, defsOf_append,
      List.singleton_append, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy
    · exact Or.inl (Or.inl rfl)
    · rcases dH y hy with e | e
      · exact Or.inl (Or.inr (Or.inl e))
      · exact Or.inr ⟨by omega, e.2⟩
    · rcases dT y hy with e | e
      · exact Or.inl (Or.inr (Or.inr e))
      · exact Or.inr ⟨e.1, by omega⟩
  · simp only [defsOf_cons, aliasDst, Option.toList_some, Option.toList_none, List.nil_append, defsOf_append,
      List.singleton_append, List.mem_cons, List.mem_append]
    rcases hy with rfl | hy | hy
    · exact Or.inl rfl
    · have := Kh'.cov y hy
      right; left
      have hne : Ah ≠ [] := fun e => by rw [e] at this; simp [defsOf] at this
      exact (defsOf_part (mk := Pole.hed) rfl).mpr ⟨hne, Or.inr this⟩
    · have := Kt'.cov y hy
      right; right
      have hne : At ≠ [] := fun e => by rw [e] at this; simp [defsOf] at this
      exact (defsOf_part (mk := Pole.tal) rfl).mpr ⟨hne, Or.inr this⟩
  · rcases opsRF_mov_cons hy with e | ⟨hyd, hy⟩
    · exact e
    · exfalso
      rcases hy with hy | ⟨-, hy⟩
      · exact hyd (reads_cel.mp hy)
      · rcases opsRF_append.mp hy with e | ⟨-, e⟩
        · exact hyd (opsRF_part (mk := Pole.hed) (fun z => reads_hed) rfl Kh'.rf e)
        · exact hyd (opsRF_part (mk := Pole.tal) (fun z => reads_tal) rfl Kt'.rf e)
  · simp only [List.mem_cons, List.mem_append] at hop
    rcases hop with rfl | rfl | hop | hop
    · rfl
    · rfl
    · split at hop
      · exact absurd hop List.not_mem_nil
      · rcases List.mem_cons.mp hop with rfl | hop
        · rfl
        · exact Kh'.tr op hop
    · split at hop
      · exact absurd hop List.not_mem_nil
      · rcases List.mem_cons.mp hop with rfl | hop
        · rfl
        · exact Kt'.tr op hop
  · refine RegsIn.cons (fun y hy => by simp [Comp.poleRegs] at hy; omega) (RegsIn.cons
      (fun y hy => by simp [Comp.poleRegs] at hy; omega) (RegsIn.append ?_ ?_))
    · split
      · exact RegsIn.nil _
      · exact RegsIn.cons (fun y hy => by simp [Comp.poleRegs] at hy; omega) Kh'.regs
    · split
      · exact RegsIn.nil _
      · exact RegsIn.cons (fun y hy => by simp [Comp.poleRegs] at hy; omega) (Kt'.regs.mono fun y hy => by omega)
  · simp only [defsOf_cons, aliasDst, Option.toList_some, Option.toList_none, List.nil_append, defsOf_append,
      List.singleton_append, List.mem_cons, List.mem_append, not_or]
    refine ⟨hrd, fun hm => ?_, fun hm => ?_⟩
    · rcases dH r hm with e | e
      · exact hrh e
      · omega
    · rcases dT r hm with e | e
      · exact hrt e
      · omega

/-- **The loop of `+kern-need`.** -/
theorem kernLoop_raw : ∀ (tgt : Need) (r : Nat) (acc : List Pole) (g g' : Comp.Gen Map) (ops : List Pole),
    kernLoop r tgt acc g = some (ops, g') → r < g.re → ¬ NMem tgt r → NB g.re tgt → Distinct tgt →
    ∃ A, ops = A ++ acc ∧ KR tgt r g g' A := by
  intro tgt
  induction tgt with
  | none =>
    intro r acc g g' ops h _ _ _ _
    simp only [kernLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, ⟨rfl, Nat.le_refl _, by simp [defsOf], fun y hy => by simp [defsOf] at hy, fun y hy => hy.elim,
      fun y hy => hy.elim, fun _ h => absurd h List.not_mem_nil, RegsIn.nil _, by simp [defsOf]⟩⟩
  | this d =>
    intro r acc g g' ops h hr hn nb _
    simp only [kernLoop] at h
    by_cases e : r = d
    · rw [if_pos e] at h; cases h
    rw [if_neg e] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hd := nb d rfl
    refine ⟨[Pole.mov r d], rfl, ⟨rfl, Nat.le_refl _, by simp [defsOf_mov], fun y hy => ?_, fun y hy => ?_,
      fun y hy => ?_, fun op hop => ?_, regsIn_one (fun y hy => by simp [Comp.poleRegs] at hy; omega), ?_⟩⟩
    · simp [defsOf_mov] at hy; exact Or.inl hy
    · simp only [NMem] at hy; simp [defsOf_mov, hy]
    · rcases opsRF_mov_cons hy with e' | ⟨-, e'⟩
      · exact e'
      · exact e'.elim
    · simp at hop; subst hop; rfl
    · simp [defsOf_mov]; exact e
  | pair p q ihp ihq =>
    intro r acc g g' ops h hr hn nb dn
    obtain ⟨dp, dq, ap⟩ := dn
    simp only [kernLoop] at h
    obtain ⟨rn, g1, h1, h⟩ := bind_some h
    rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨A, eA, K⟩ := kernBoth_raw (h := p) (t := q)
      (fun x acc g g' ops hk hx hnx bh => ihp x acc g g' ops hk hx hnx bh dp)
      (fun x acc g g' ops hk hx hnx bt => ihq x acc g g' ops hk hx hnx bt dq) ap
      (fun e => by have := nb _ (Or.inl e); simp at this) (fun e => by have := nb _ (Or.inr e); simp at this)
      (fun y hy => by have := nb y (Or.inl hy); simp; omega) (fun y hy => by have := nb y (Or.inr hy); simp; omega)
      (by simp) (by simp; omega) (fun e => hn (Or.inl e)) (fun e => hn (Or.inr e)) h
    refine ⟨A, eA, ⟨by rw [K.gen], by have := K.le; simp at this; omega, K.nd, fun y hy => ?_,
      fun y hy => K.cov y (Or.inr hy), K.rf, K.tr, K.regs, K.nsrc⟩⟩
    rcases K.defs y hy with e | e
    · rcases e with e | e
      · subst e; exact Or.inr ⟨Nat.le_refl _, by have := K.le; simp at this; omega⟩
      · exact Or.inl e
    · exact Or.inr ⟨by simp at e; omega, e.2⟩
  | both d h t ihh iht =>
    intro r acc g g' ops hk hr hn nb dn
    obtain ⟨dh, dt, ap, ndh, ndt⟩ := dn
    simp only [kernLoop] at hk
    exact kernBoth_raw (h := h) (t := t)
      (fun x acc g g' ops hk hx hnx bh => ihh x acc g g' ops hk hx hnx bh dh)
      (fun x acc g g' ops hk hx hnx bt => iht x acc g g' ops hk hx hnx bt dt) ap ndh ndt
      (fun y hy => nb y (Or.inr (Or.inl hy))) (fun y hy => nb y (Or.inr (Or.inr hy))) (nb d (Or.inl rfl)) hr
      (fun e => hn (Or.inr (Or.inl e))) (fun e => hn (Or.inr (Or.inr e))) hk

/-! ## `+sure-loop` -/

theorem defd_of_ifget {g g1 : Comp.Gen Map} {o : Nat} {b : Blob} {A : List Pole}
    (hb : HoonMap.get g.blocks o = some b)
    (hg : ∀ k, HoonMap.get g1.blocks k = if k = o then some (pre A b) else HoonMap.get g.blocks k) {y : Nat} :
    Defd g1.blocks y ↔ Defd g.blocks y ∨ y ∈ defsOf A := by
  have e : ∀ k, HoonMap.get g1.blocks k = HoonMap.get (HoonMap.put g.blocks o (pre A b)) k := fun k => by
    rw [hg k]; by_cases e : k = o
    · subst e; simp [get_put_self]
    · simp [e, get_put_ne e]
  rw [← defd_prepend hb]
  simp only [defd_iff, e]

end Raw
end SkaModel
end Formalization
