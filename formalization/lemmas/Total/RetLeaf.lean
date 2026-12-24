import lemmas.Total.Ret
import lemmas.RunS.RunZero

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Totality of `+run`: the two cases without a sub-run, `[%0 ax]` and `[%1 k]` (track TOT, 2026-12-17)

The cases of `$` of `+run` that the induction on the nomm starts from, for the model `runLCX` at every call law and
every hint flag (so for `runLCHR`, the model of `+run` at mono `&`).

* `+from` (Hoon line 6266) at an axis above 1 returns: `+from-sure` crashes only at the axis 0 and, for an empty
  need, at the axis 1, and `+ent-ne` (the crash `%flat-ne`) is not reached, because the need of an entry seen
  from above is not empty.  It keeps (LOOK0): a look at `x` becomes a look at `(peg ax x)`, which is not 0, and a
  new look is at `ax`.  This is where looks are made, and why none is at the axis 0.
* `[%0 ax]` returns toward every goal under (LOOK0) of the goal's need (`runLCX_n0_ret`).
* `[%1 k]` returns toward every goal under (LOOK0) of the goal's need, with every entry of the need at a block
  (`runLCX_n1_ret`).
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
        · rw [if_neg (by omega)]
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
  rw [if_neg (by omega), if_neg (show ¬ 0 ∈ HoonSet.toList sur.lok from h0)]
  by_cases hn : sur.ned = Need.none
  · rw [if_pos hn, if_neg (by omega)]
    have hge := fromLok_ge hax h0
    refine ⟨_, rfl, fun h => by have := hge 0 h; omega, ?_⟩
    have hs : HoonSet.small (if HoonSet.isEmpty sur.lok then setOne ax else setRun (Hoon.pegF ax) sur.lok : LS) =
        false := by
      apply Bool.eq_false_iff.mpr
      intro hsm
      rw [HoonSet.small_iff] at hsm
      by_cases he : HoonSet.isEmpty sur.lok = true
      · rw [if_pos he] at hsm hge
        have h1 := hsm ax ((zmem_setOne ax ax).mpr rfl)
        omega
      · rw [if_neg he] at hsm hge
        have hne : HoonSet.toList sur.lok ≠ [] := fun e => he ((HoonSet.isEmpty_iff _).mpr e)
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
        have hm : Hoon.pegF ax x ∈ HoonSet.toList (setRun (Hoon.pegF ax) sur.lok : LS) :=
          (zmem_setRun _ _ _).mpr ⟨x, hx, rfl⟩
        have h1 := hsm _ hm
        have h2 := hge _ hm
        omega
    simp [sureEmpty, hs]
  · rw [if_neg hn]
    have hge := setRun_ge hax h0
    refine ⟨_, rfl, fun h => by have := hge 0 h; omega, ?_⟩
    have hp : fromPath sur.ned ax ≠ Need.none := by
      rw [fromPath]
      rw [dif_neg (by omega)]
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

/-! ## The goal as a need -/

theorem look0L_ofSure_this (r : Nat) : Look0L (ofSure ⟨Need.this r, HoonSet.empty⟩ : Lazy LS) :=
  ⟨fun h => HoonSet.mem_empty 0 h, fun _ h => (by cases h)⟩

/-- `+bomb` returns. -/
theorem bombL_ret (miss : Option Nat) (g : Gen TM) (hm : ∀ x, miss = some x → Blk g x) :
    RetK (bombL miss : CM TM (NextL LS)) g :=
  Ret.bind (emit_ret _ g (FinB.bom hm)) fun _ _ h => Ret.pure h.1

/-- `+simple-next` returns, and the need it hands back has (LOOK0) when the goal's need has. -/
theorem simpleNextL_ret (goal : CGoalL LS) (g : Gen TM) (h0 : ∀ laz th, goal = CGoalL.next laz th → Look0L laz)
    (hgb : GoalB g goal) :
    Ret (simpleNextL goal : CM TM (NextL LS)) g (fun nex g' => Keeps g g' ∧ Look0L nex.laz) := by
  cases goal with
  | next laz th => exact Ret.pure ⟨Keeps.refl g, h0 laz th rfl⟩
  | done =>
    exact Ret.bind (re_ret g) fun r g1 k1 => Ret.bind (emit_ret _ g1 (FinB.leaf rfl rfl)) fun o g2 h2 =>
      Ret.pure ⟨k1.trans h2.1, look0L_ofSure_this r⟩
  | pick z o =>
    exact Ret.bind (re_ret g) fun r g1 k1 =>
      Ret.bind (emit_ret _ g1 (FinB.brn (hgb.1.1.keep k1) hgb.1.2 (hgb.2.1.keep k1) hgb.2.2)) fun o' g2 h2 =>
      Ret.pure ⟨k1.trans h2.1, look0L_ofSure_this r⟩

/-! ## The two cases -/

section Cases

variable (env : CallEnv)
  (call : (CGoalL LS → List Nat → CM TM (NextL LS)) → (CGoalL LS → List Nat → CM TM (NextL LS)) → Nomm → Nomm →
    Option (Bell × Option Noun) → Option Nomm → CGoalL LS → List Nat → CM TM (NextL LS))
  (hint : Option ((Nomm → NeedOrd → Bool) × Bool)) (sup : Option Nomm) (region : List Nat)

/-- **`[%0 ax]` returns** toward every goal whose need has (LOOK0), from every state.  At the axis 0 the code is
a `%bom`.  At an axis above 1 the only crash sites are in `+from`, which returns (`fromL_ret`). -/
theorem runLCX_n0_ret (ax : Nat) (goal : CGoalL LS) (g : Gen TM)
    (h0 : ∀ laz th, goal = CGoalL.next laz th → Look0L laz) (hgb : GoalB g goal) :
    RetK (runLCX env call hint sup (Nomm.n0 ax) goal region) g := by
  simp only [runLCX]
  split
  · exact bombL_ret _ g (by miss_blk goal hgb)
  · rename_i hax0
    refine Ret.bind (simpleNextL_ret goal g h0 hgb) fun nex g' h => ?_
    split
    · exact Ret.pure h.1
    · rename_i hax1
      obtain ⟨laz', e, _, _⟩ := fromL_ret (ax := ax) (by omega) h.2
      rw [e]
      exact Ret.pure h.1

/-- **`[%1 k]` returns** toward every goal whose need has (LOOK0) and has its entries at blocks.  The crash sites
are those of `+mede`: `+sure-require-look` (excluded by (LOOK0)) and `+add-ops` at the block of each entry. -/
theorem runLCX_n1_ret (k : Noun) (goal : CGoalL LS) (g : Gen TM)
    (h0 : ∀ laz th, goal = CGoalL.next laz th → Look0L laz ∧ ∀ e ∈ laz.ents, Blk g e.o) (hgb : GoalB g goal) :
    RetK (runLCX env call hint sup (Nomm.n1 k) goal region) g := by
  simp only [runLCX]
  cases goal with
  | done =>
    exact RetK.bind (re_ret g) fun r g1 _ => Ret.bind (emit_ret _ g1 (FinB.leaf rfl rfl)) fun o g2 h2 => Ret.pure h2.1
  | pick z o =>
    show RetK (if k = A 0 then _ else if k = A 1 then _ else _) g
    split
    · exact RetK.pure _ g
    · split
      · exact RetK.pure _ g
      · exact bombL_ret _ g (fun _ e => by cases e)
  | next laz th =>
    obtain ⟨hl, hb⟩ := h0 laz th rfl
    exact Ret.bind (medeL_ret hl hb th (FinB.hop hgb.1 hgb.2) k) fun o g' h => Ret.pure h.1

end Cases

/-! ## The model of `+run` at mono `&` -/

/-- **`runModel` at mono `&` returns on `[%0 ax]`** toward every goal whose need has (LOOK0), from every state. -/
theorem runModel_mono_n0_ret (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (ax : Nat)
    (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (h0 : ∀ laz th, goal = CGoalL.next laz th → Look0L laz) (hgb : GoalB s.g goal) :
    ∃ r, runModel true env snd sup (Nomm.n0 ax) goal region s = some r := by
  show ∃ r, liftS (runLCHR env snd true sup (Nomm.n0 ax) goal region) s = some r
  exact (Ret.liftS (s := s) (runLCX_n0_ret env _ _ sup region ax goal s.g h0 hgb)).some

/-- **`runModel` at mono `&` returns on `[%1 k]`** toward every goal whose need has (LOOK0) and has its entries
at blocks. -/
theorem runModel_mono_n1_ret (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (k : Noun)
    (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (h0 : ∀ laz th, goal = CGoalL.next laz th → Look0L laz ∧ ∀ e ∈ laz.ents, Blk s.g e.o)
    (hgb : GoalB s.g goal) :
    ∃ r, runModel true env snd sup (Nomm.n1 k) goal region s = some r := by
  show ∃ r, liftS (runLCHR env snd true sup (Nomm.n1 k) goal region) s = some r
  exact (Ret.liftS (s := s) (runLCX_n1_ret env _ _ sup region k goal s.g h0 hgb)).some

end Formalization.SkaModel.Total
