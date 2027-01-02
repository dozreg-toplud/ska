import proofs.Total.Ret
import proofs.Sound.Run.RunZero

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Totality of `+run`: the two cases without a sub-run, `[%0 ax]` and `[%1 k]`

The cases of `$` of `+run` that the induction on the nomm starts from, for the model `runLCX` at every call law and
every hint flag (so for `runLCHR`, the model of `+run` at mono `&`).

* `+from` at an axis above 1 returns: `+from-sure` crashes only at the axis 0 and, for an empty
  need, at the axis 1, and `+ent-ne` (the crash `%flat-ne`) is not reached, because the need of an entry seen
  from above is not empty.  It keeps (LOOK0): a look at `x` becomes a look at `(peg ax x)`, which is not 0, and a
  new look is at `ax`.  This is where looks are made, and why none is at the axis 0.
* `[%1 k]` returns toward every goal under (LOOK0) of the goal's need, with every entry of the need at a block
  (`runLCX_n1_th`, `RetRun.lean`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## `+from` -/

/-- `(peg a b)` is above 1 for `a` above 1 and `b` not 0. -/
theorem pegF_ge (a : Nat) (ha : 2 ≤ a) : ∀ (b : Nat), 1 ≤ b → 2 ≤ Hoon.pegF a b := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro hb
    rw [Hoon.pegF]
    split
    · exact ha
    · split
      · omega
      · split
        · omega
        · rw [ite_eq_right (by omega)]
          have := ih (b / 2) (by omega) (by omega)
          omega

/-- The looks of `+from-sure`: no axis 0 and no axis 1, from looks with no axis 0. -/
theorem fromLok_ge {ax : Nat} (hax : 2 ≤ ax) {lok : LS} (h0 : 0 ∉ HoonSet.toList lok) :
    ∀ y ∈ HoonSet.toList (if HoonSet.isEmpty lok then setOne ax else setRun (Hoon.pegF ax) lok : LS), 2 ≤ y := by
  intro y hy
  split at hy
  · rw [zmem_setOne] at hy; omega
  · rw [zmem_setRun] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact pegF_ge ax hax x (Nat.pos_of_ne_zero fun e => h0 (e ▸ hx))

theorem setRun_ge {ax : Nat} (hax : 2 ≤ ax) {lok : LS} (h0 : 0 ∉ HoonSet.toList lok) :
    ∀ y ∈ HoonSet.toList (setRun (Hoon.pegF ax) lok : LS), 2 ≤ y := by
  intro y hy
  rw [zmem_setRun] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact pegF_ge ax hax x (Nat.pos_of_ne_zero fun e => h0 (e ▸ hx))

/-- `+from-sure` at an axis above 1 returns under (LOOK0), keeps (LOOK0), and its need is not empty. -/
theorem fromSure_ret {ax : Nat} (hax : 2 ≤ ax) {sur : Sure LS} (h0 : Look0 sur) :
    ∃ sur', fromSure ax sur = some sur' ∧ Look0 sur' ∧ sureEmpty sur' = false := by
  unfold fromSure
  rw [ite_eq_right (by omega), ite_eq_right (show ¬ 0 ∈ HoonSet.toList sur.lok from h0)]
  by_cases hn : sur.ned = Need.none
  · rw [ite_eq_left hn, ite_eq_right (by omega)]
    have hge := fromLok_ge hax h0
    refine ⟨_, rfl, fun h => by have := hge 0 h; omega, ?_⟩
    have hs : HoonSet.small (if HoonSet.isEmpty sur.lok then setOne ax else setRun (Hoon.pegF ax) sur.lok : LS) =
        false := by
      apply Bool.eq_false_iff.mpr
      intro hsm
      rw [HoonSet.small_iff] at hsm
      by_cases he : HoonSet.isEmpty sur.lok = true
      · rw [ite_eq_left he] at hsm hge
        have h1 := hsm ax ((zmem_setOne ax ax).mpr rfl)
        omega
      · rw [ite_eq_right he] at hsm hge
        have hne : HoonSet.toList sur.lok ≠ [] := fun e => he ((HoonSet.isEmpty_iff _).mpr e)
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
        have hm : Hoon.pegF ax x ∈ HoonSet.toList (setRun (Hoon.pegF ax) sur.lok : LS) :=
          (zmem_setRun _ _ _).mpr ⟨x, hx, rfl⟩
        have h1 := hsm _ hm
        have h2 := hge _ hm
        omega
    simp [sureEmpty, hs]
  · rw [ite_eq_right hn]
    have hge := setRun_ge hax h0
    refine ⟨_, rfl, fun h => by have := hge 0 h; omega, ?_⟩
    have hp : fromPath sur.ned ax ≠ Need.none := by
      rw [fromPath]
      rw [dite_eq_right (by omega)]
      split <;> simp
    simp [sureEmpty, hp]

/-- The `turn` of `+from` over the entries returns under (LOOK0), keeps (LOOK0) and the blocks of the entries. -/
theorem fromEnts_ret {ax : Nat} (hax : 2 ≤ ax) : ∀ (es : List (LazyEnt LS)), (∀ e ∈ es, Look0 e.sure) →
    ∃ es', fromEnts ax es = some es' ∧ (∀ e ∈ es', Look0 e.sure) ∧
      es'.map (fun e => e.o) = es.map (fun e => e.o) := by
  intro es
  induction es with
  | nil => intro _; exact ⟨[], rfl, fun _ h => (by cases h), rfl⟩
  | cons e rest ih =>
    intro h
    obtain ⟨s', e1, l1, ne1⟩ := fromSure_ret hax (h e List.mem_cons_self)
    obtain ⟨es', e2, l2, o2⟩ := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    refine ⟨{ e with sure := s' } :: es', ?_, ?_, ?_⟩
    · simp [fromEnts, e1, e2, entNe, ne1]
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | hm
      · exact l1
      · exact l2 e' hm
    · simp [o2]

/-- **`+from` at an axis above 1 returns** under (LOOK0), and keeps (LOOK0) and the blocks of the entries. -/
theorem fromL_ret {ax : Nat} (hax : 2 ≤ ax) {laz : Lazy LS} (h0 : Look0L laz) :
    ∃ laz', fromL ax laz = some laz' ∧ Look0L laz' ∧
      laz'.ents.map (fun e => e.o) = laz.ents.map (fun e => e.o) := by
  obtain ⟨s', e1, l1, _⟩ := fromSure_ret hax h0.1
  obtain ⟨es', e2, l2, o2⟩ := fromEnts_ret hax laz.ents h0.2
  exact ⟨⟨s', es'⟩, by simp [fromL, e1, e2], ⟨l1, l2⟩, o2⟩

/-! ## The two cases -/

section Cases

variable (env : CallEnv)
  (call : (CGoalL LS → List Nat → CM TM (NextL LS)) → (CGoalL LS → List Nat → CM TM (NextL LS)) → Nomm → Nomm →
    Option (Bell × Option Noun × SiteK) → CGoalL LS → List Nat → CM TM (NextL LS))
  (hint : Option ((Nomm → NeedOrd → Bool) × Bool)) (region : List Nat)

end Cases

end Formalization.SkaModel.Total
