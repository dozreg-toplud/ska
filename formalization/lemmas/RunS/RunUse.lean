import lemmas.RunS.RunStep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (USES) of a step at one block (track RN1, run thirty-six, Fable 5.2, 2026-12-21)

The pass of (HOME) (`RunFamDef.lean`) asks of every step which registers the blocks that it changes or makes
NAME.  The laws said which registers a step defines (`DefsG`) and nothing of the registers that it reads.  This
file states the frame of the names of a step at one block `o` of the `Gen` part of the state, as `DefsG` is
stated, and the leaves that the law of `+meet` (`RunMeet.lean`, `RunMeetLax.lean`) is made of.

* `UseG g g' o P`: a register that the block `o` or a new block names in the open code behind the step is a new
  register, a register of `P`, or one that the block `o` named before (the cut of `+meet-lax` moves the code of
  `o` to a new block); a new proxy is a new register and stands for a new register or one of `P`.  What the other
  old blocks name is said by the `Step` (`Step.frameU`).
* `UseG.refl`, `UseG.wide`, `UseG.trans` (two steps in a row, the second at `o` or at a block that the first
  made).
* `useG_leaf`: new proxies and registers, then ops in front of the block.
* `kernLoop_regs` (moved here from `lemmas/Fin/FinPre.lean`): an op of `+kern-need` names the source, a register
  of the need or a new register.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- The registers that a block names: those of its ops and of its terminator. -/
abbrev bregs (b : Blob) : List Nat := b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin

/-- **(USES) of a step at the block `o`.**  In the open code behind the step, a register that the block `o` or a
new block names is new, of `P`, or one that the block `o` named before; a new proxy is a new register and
stands for a new register or one of `P`. -/
structure UseG (g g' : Gen TM) (o : Nat) (P : Nat → Prop) : Prop where
  new : ∀ y b', (y = o ∨ g.bo ≤ y) → HoonMap.get (unpM g') y = some b' → ∀ x ∈ bregs b',
    g.re ≤ x ∨ P x ∨ ∃ b, HoonMap.get (unpM g) o = some b ∧ x ∈ bregs b
  cond : ∀ k e, HoonMap.get g'.cond k = some e →
    HoonMap.get g.cond k = some e ∨ (g.re ≤ k ∧ (g.re ≤ e.1 ∨ P e.1))
  /-- (FAM-PAR), since the forty-first run (2026-12-22): the same of the PARAMETERS of the block `o` and of a new
  block: a parameter is new, of `P`, or one that the block `o` had before. -/
  par : ∀ y b', (y = o ∨ g.bo ≤ y) → HoonMap.get (unpM g') y = some b' → ∀ x ∈ b'.par,
    g.re ≤ x ∨ P x ∨ ∃ b, HoonMap.get (unpM g) o = some b ∧ x ∈ b.par

/-- A block of the open code of a well formed state is at a label. -/
theorem GOK.unp_lt {g : Gen TM} (h : GOK g) {y : Nat} {b : Blob} (hb : HoonMap.get (unpM g) y = some b) :
    y < g.bo := by
  obtain ⟨s, rfl, hs⟩ := h
  rw [get_unpM] at hb
  cases hr : HoonMap.get s.g.blocks y with
  | none => rw [hr] at hb; cases hb
  | some b0 => exact (hs.lab y b0 hr).1

theorem UseG.refl {g : Gen TM} (hok : GOK g) (o : Nat) (P : Nat → Prop) : UseG g g o P :=
  ⟨fun y b' hy hb' x hx => by
    rcases hy with rfl | hy
    · exact Or.inr (Or.inr ⟨b', hb', hx⟩)
    · have := hok.unp_lt hb'; omega,
   fun k e hk => Or.inl hk,
   fun y b' hy hb' x hx => by
    rcases hy with rfl | hy
    · exact Or.inr (Or.inr ⟨b', hb', hx⟩)
    · have := hok.unp_lt hb'; omega⟩

theorem UseG.wide {g g' : Gen TM} {o : Nat} {P P' : Nat → Prop} (h : UseG g g' o P)
    (hP : ∀ x, P x → g.re ≤ x ∨ P' x) : UseG g g' o P' :=
  ⟨fun y b' hy hb' x hx => by
    rcases h.new y b' hy hb' x hx with h1 | h1 | h1
    · exact Or.inl h1
    · rcases hP x h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h1),
   fun k e hk => by
    rcases h.cond k e hk with h1 | ⟨h1, h2 | h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, Or.inl h2⟩
    · exact Or.inr ⟨h1, hP _ h2⟩,
   fun y b' hy hb' x hx => by
    rcases h.par y b' hy hb' x hx with h1 | h1 | h1
    · exact Or.inl h1
    · rcases hP x h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h1)⟩

/-- **Two steps in a row**: the second at the block `o` or at a block that the first made. -/
theorem UseG.trans {g g1 g2 : Gen TM} {o o2 : Nat} {P P2 : Nat → Prop} {T1 : Nat → Prop}
    {Tg1 Tg2 : List Nat → Prop} (hok : GOK g) (h1 : UseG g g1 o P) (s1 : StepU g g1 T1 Tg1)
    (h2 : UseG g1 g2 o2 P2) (s2 : StepU g1 g2 (· = o2) Tg2) (ho2 : o2 = o ∨ g.bo ≤ o2)
    (hP : ∀ x, P2 x → g.re ≤ x ∨ P x) : UseG g g2 o P := by
  refine ⟨fun y b' hy hb' x hx => ?_, fun k e hk => ?_, fun y b' hy hb' x hx => ?_⟩
  rotate_left 2
  · by_cases hc : y = o2 ∨ g1.bo ≤ y
    · rcases h2.par y b' hc hb' x hx with h3 | h3 | ⟨b1, hb1, hx1⟩
      · exact Or.inl (Nat.le_trans s1.re_le h3)
      · rcases hP x h3 with h4 | h4
        · exact Or.inl h4
        · exact Or.inr (Or.inl h4)
      · exact h1.par o2 b1 ho2 hb1 x hx1
    · have hc' := not_or.1 hc
      rw [s2.frameU (s1.ok hok) y (Nat.lt_of_not_le hc'.2) hc'.1] at hb'
      exact h1.par y b' hy hb' x hx
  · by_cases hc : y = o2 ∨ g1.bo ≤ y
    · rcases h2.new y b' hc hb' x hx with h3 | h3 | ⟨b1, hb1, hx1⟩
      · exact Or.inl (Nat.le_trans s1.re_le h3)
      · rcases hP x h3 with h4 | h4
        · exact Or.inl h4
        · exact Or.inr (Or.inl h4)
      · exact h1.new o2 b1 ho2 hb1 x hx1
    · have hc' := not_or.1 hc
      rw [s2.frameU (s1.ok hok) y (Nat.lt_of_not_le hc'.2) hc'.1] at hb'
      exact h1.new y b' hy hb' x hx
  · rcases h2.cond k e hk with h3 | ⟨h3, h4 | h4⟩
    · exact h1.cond k e h3
    · exact Or.inr ⟨Nat.le_trans s1.re_le h3, Or.inl (Nat.le_trans s1.re_le h4)⟩
    · exact Or.inr ⟨Nat.le_trans s1.re_le h3, hP _ h4⟩

/-- **New proxies and registers, then ops in front of the block `o`** (the twin of `leaf_ops`): the ops name,
as the open code reads them, new registers or registers of `P`. -/
theorem useG_leaf {o : Nat} {g g2 g' : Gen TM} {K : List Pole} {P : Nat → Prop} (hok : GOK g) (hok' : GOK g')
    (hrest : g2 = { g with re := g2.re, cond := g2.cond }) (ha : addOps o K g2 = some ((), g'))
    (hu : ∀ b, HoonMap.get (unpM g) o = some b →
      HoonMap.get (unpM g') o = some ⟨b.par, K.map (renPole (unproxy g2.cond)) ++ b.body, b.fin⟩)
    (hc : g'.cond = g2.cond)
    (hcn : ∀ k e, HoonMap.get g2.cond k = some e →
      HoonMap.get g.cond k = some e ∨ (g.re ≤ k ∧ (g.re ≤ e.1 ∨ P e.1)))
    (hKP : ∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, g.re ≤ unproxy g2.cond x ∨ P (unproxy g2.cond x)) :
    UseG g g' o P := by
  have hbl : g2.blocks = g.blocks := by rw [hrest]
  have hbo : g2.bo = g.bo := by rw [hrest]
  have hd : g2.drop = false := by
    have e : g2.drop = g.drop := by rw [hrest]
    rw [e]; exact hok.nodrop
  obtain ⟨b0, hb0, hg'⟩ := addOps_inv ha hd
  have hbo' : g'.bo = g.bo := by rw [hg']; exact hbo
  refine ⟨fun y b' hy hb' x hx => ?_, fun k e hk => hcn k e (by rw [← hc]; exact hk),
    fun y b' hy hb' x hx => ?_⟩
  rotate_left
  · rcases hy with rfl | hy
    · have hub : HoonMap.get (unpM g) y = some (renBlob (unproxy g.cond) b0) := by
        rw [get_unpM, ← hbl, hb0]; rfl
      rw [hu _ hub] at hb'
      cases hb'
      exact Or.inr (Or.inr ⟨_, hub, hx⟩)
    · have := hok'.unp_lt hb'
      omega
  rcases hy with rfl | hy
  · have hub : HoonMap.get (unpM g) y = some (renBlob (unproxy g.cond) b0) := by
      rw [get_unpM, ← hbl, hb0]; rfl
    rw [hu _ hub] at hb'
    cases hb'
    rcases List.mem_append.1 hx with hx | hx
    · have hx' : x ∈ (K.map (renPole (unproxy g2.cond)) ++ (renBlob (unproxy g.cond) b0).body).flatMap
          Opt.poleRegs := hx
      rw [List.flatMap_append] at hx'
      rcases List.mem_append.1 hx' with hx' | hx'
      · obtain ⟨p', hp', hxp⟩ := List.mem_flatMap.1 hx'
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
        rw [poleRegs_renPole] at hxp
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hxp
        rcases hKP p hp r hr with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨_, hub, List.mem_append_left _ hx'⟩)
    · exact Or.inr (Or.inr ⟨_, hub, List.mem_append_right _ hx⟩)
  · have := hok'.unp_lt hb'
    omega

/-- The registers of a move or an immediate of `LopIn S D` are in `S` or in `D`. -/
theorem LopIn.regs {S D : List Nat} {p : Pole} (h : LopIn S D p) : ∀ y ∈ Opt.poleRegs p, y ∈ S ∨ y ∈ D := by
  intro y hy
  cases p <;> first
    | exact h.elim
    | (simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
       first
        | (rcases hy with rfl | rfl
           · exact Or.inl h.1
           · exact Or.inr h.2)
        | (subst hy; exact Or.inr h))

/-! ## The registers of the ops of `+kern-need` (from `lemmas/Fin/FinPre.lean`, track FIN, run four) -/

/-- Only `re-gen` differs. -/
theorem reOnly_trans {g g1 g2 : Gen TM} (h1 : g1 = { g with re := g1.re }) (h2 : g2 = { g1 with re := g2.re }) :
    g2 = { g with re := g2.re } := by
  rw [h2, h1]

/-- (REGS) of `+kern-need`: only `re-gen` grows, and an op that it adds names the source, a register of the
need or a new one. -/
def KernRegs (ned : Need) (k : Nat → List Pole → CM TM (List Pole)) : Prop :=
  ∀ (r : Nat) (ops : List Pole) (g g' : Gen TM) (ops' : List Pole), k r ops g = some (ops', g') →
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ ∀ p ∈ ops', p ∈ ops ∨
      ∀ x ∈ Opt.poleRegs p, x = r ∨ x ∈ flattenNeed ned ∨ (g.re ≤ x ∧ x < g'.re)

theorem kernBoth_regs {h t : Need} {kh kt : Nat → List Pole → CM TM (List Pole)}
    (hh : KernRegs h kh) (ht : KernRegs t kt) (r d : Nat) (ops : List Pole) (g g' : Gen TM)
    (ops' : List Pole) (hk : kernBoth r d kh kt ops g = some (ops', g')) :
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ ∀ p ∈ ops', p ∈ ops ∨ ∀ x ∈ Opt.poleRegs p,
      x = r ∨ x = d ∨ x ∈ flattenNeed h ∨ x ∈ flattenNeed t ∨ (g.re ≤ x ∧ x < g'.re) := by
  unfold kernBoth at hk
  obtain ⟨rt, g1, e1, hk⟩ := bindC_some hk
  have e1' : some (g.re, { g with re := g.re + 1 }) = some (rt, g1) := e1
  cases e1'
  obtain ⟨opsT, g2, eT, hk⟩ := bindC_some hk
  obtain ⟨hg2, hre2, hT⟩ := ht g.re ops _ g2 opsT eT
  obtain ⟨rh, g3, e3, hk⟩ := bindC_some hk
  have e3' : some (g2.re, { g2 with re := g2.re + 1 }) = some (rh, g3) := e3
  cases e3'
  obtain ⟨opsH, g4, eH, hk⟩ := bindC_some hk
  obtain ⟨hg4, hre4, hH⟩ := hh g2.re _ _ g4 opsH eH
  have hre2' : g.re + 1 ≤ g2.re := hre2
  have hre4' : g2.re + 1 ≤ g4.re := hre4
  by_cases hrd : r = d
  · rw [if_pos hrd] at hk; simp [crashM] at hk
  · rw [if_neg hrd] at hk
    have hk' : some ((_ : List Pole), g4) = some (ops', g') := hk
    cases hk'
    refine ⟨?_, by omega, fun p hp => ?_⟩
    · exact reOnly_trans (g := g) (g1 := g2) hg2 hg4
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Or.inr (fun x hx => by
        simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Or.inr (fun x hx => by
        simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
        exact Or.inr (Or.inl hx))
    have hp1 : p = Pole.hed d g2.re ∨ p ∈ opsH := mem_ite_cons hp
    rcases hp1 with rfl | hp1
    · exact Or.inr (fun x hx => by
        simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
    rcases hH p hp1 with hp2 | hd
    · have hp3 : p = Pole.tal d g.re ∨ p ∈ opsT := mem_ite_cons hp2
      rcases hp3 with rfl | hp3
      · exact Or.inr (fun x hx => by
          simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
      rcases hT p hp3 with hp4 | hd
      · exact Or.inl hp4
      · exact Or.inr (fun x hx => by
          rcases hd x hx with h1 | h1 | h1
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by have : g.re + 1 ≤ x := h1.1; omega, by omega⟩))))
    · exact Or.inr (fun x hx => by
        rcases hd x hx with h1 | h1 | h1
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by have : g2.re + 1 ≤ x := h1.1; omega, h1.2⟩))))

theorem kernLoop_regs : ∀ (ned : Need), KernRegs ned (fun r ops => kernLoop r ned ops)
  | Need.none => by
    intro r ops g g' ops' h
    simp only [kernLoop] at h
    have h' : some (ops, g) = some (ops', g') := h
    cases h'
    exact ⟨rfl, Nat.le_refl _, fun p hp => Or.inl hp⟩
  | Need.this d => by
    intro r ops g g' ops' h
    simp only [kernLoop] at h
    by_cases hrd : r = d
    · rw [if_pos hrd] at h; simp [crashM] at h
    · rw [if_neg hrd] at h
      have h' : some (Pole.mov r d :: ops, g) = some (ops', g') := h
      cases h'
      refine ⟨rfl, Nat.le_refl _, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact Or.inr (fun x hx => by
          simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (by simp [flattenNeed])))
      · exact Or.inl hp
  | Need.pair p q => by
    intro r ops g g' ops' h
    simp only [kernLoop] at h
    obtain ⟨rn, g0, e0, h⟩ := bindC_some h
    have e0' : some (g.re, { g with re := g.re + 1 }) = some (rn, g0) := e0
    cases e0'
    obtain ⟨hg, hre, hd⟩ := kernBoth_regs (kernLoop_regs p) (kernLoop_regs q) r g.re ops _ g' ops' h
    have hre' : g.re + 1 ≤ g'.re := hre
    refine ⟨by rw [hg], by omega, fun x hx => (hd x hx).imp id (fun h' d hdd => ?_)⟩
    rcases h' d hdd with h1 | h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inl (by simp [flattenNeed, h1]))
    · exact Or.inr (Or.inl (by simp [flattenNeed, h1]))
    · exact Or.inr (Or.inr ⟨by have : g.re + 1 ≤ d := h1.1; omega, h1.2⟩)
  | Need.both d hh t => by
    intro r ops g g' ops' h
    simp only [kernLoop] at h
    obtain ⟨hg, hre, hd⟩ := kernBoth_regs (kernLoop_regs hh) (kernLoop_regs t) r d ops g g' ops' h
    refine ⟨hg, hre, fun x hx => (hd x hx).imp id (fun h' y hy => ?_)⟩
    rcases h' y hy with h1 | h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (by simp [flattenNeed, h1]))
    · exact Or.inr (Or.inl (by simp [flattenNeed, h1]))
    · exact Or.inr (Or.inl (by simp [flattenNeed, h1]))
    · exact Or.inr (Or.inr h1)
  | Need.lax gg d hh t => by
    intro r ops g g' ops' h
    simp only [kernLoop] at h
    by_cases hrd : r = d
    · rw [if_pos hrd] at h; simp [crashM] at h
    · rw [if_neg hrd] at h
      have h' : some (laxWholeOps r gg d hh t ++ ops, g) = some (ops', g') := h
      cases h'
      refine ⟨rfl, Nat.le_refl _, fun p hp => ?_⟩
      rcases List.mem_append.1 hp with hp | hp
      · exact Or.inr (fun x hx => (regs_laxWhole r gg d hh t p hp x hx).imp id Or.inl)
      · exact Or.inl hp

/-- `+kern-need`: only `re-gen` grows, and its ops name the source, a register of the need or a new one. -/
theorem kernNeed_regs {r : Nat} {ned : Need} {g g' : Gen TM} {ops : List Pole}
    (h : kernNeed r ned g = some (ops, g')) :
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧
      ∀ p ∈ ops, ∀ x ∈ Opt.poleRegs p, x = r ∨ x ∈ flattenNeed ned ∨ (g.re ≤ x ∧ x < g'.re) := by
  obtain ⟨hg, hre, hr⟩ := kernLoop_regs ned r [] g g' ops h
  exact ⟨hg, hre, fun p hp => (hr p hp).elim (fun h => nomatch h) id⟩

end Formalization.SkaModel.RunSpec
