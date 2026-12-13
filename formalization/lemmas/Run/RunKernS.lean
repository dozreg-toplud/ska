import lemmas.Run.RunSeg

/-! # The shape of the code after `+kern` (track RN1, 2026-12-11)

`RunKern.lean` says what the code after `+kern` computes.  Here: which registers its ops name and define, and
which proxies it makes, read off the model with no run (`WS`); then what `+kern` makes of a segment whose need is
pending at its head (`StructP.kern`).

1. `kernLoop_stat`: the ops of `+kern-need` define every register of the need, and beside the source name only
   registers of the need and new ones.
2. `WS`: what a walk of `+kern` leaves at the ops level; `WS.append`.
3. `kern_gate_stat`, `walk_ws`, `kern_stat`: the gate, `+walk-lazy`, `+kern`.
4. `DefTo.prep`, `StructP.kern`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The ops of `+kern-need` -/

/-- `d` is the destination of an op of `K`. -/
theorem mem_dst {K : List Pole} {d : Nat} : d ∈ K.filterMap Opt.aliasDst ↔ ∃ p ∈ K, Opt.aliasDst p = some d :=
  List.mem_filterMap

theorem mem_partOps {p op : Pole} {K : List Pole} (h : p ∈ partOps op K) : p = op ∨ p ∈ K := by
  unfold partOps at h
  split at h
  · cases h
  · exact List.mem_cons.1 h

theorem mem_partOps_of_mem {p : Pole} (op : Pole) {K : List Pole} (h : p ∈ K) : p ∈ partOps op K := by
  unfold partOps
  split
  · rename_i hK; rw [hK] at h; cases h
  · exact List.mem_cons_of_mem _ h

/-- What the ops of a loop of `+kern-need` for the need `ned` name and define: beside the source `r`, registers
of the need and new registers; every register of the need is defined. -/
def KernStat (ned : Need) (k : Nat → List Pole → CM TM (List Pole)) : Prop :=
  ∀ (r : Nat) (ops : List Pole) (g g' : Gen TM) (ops' : List Pole), k r ops g = some (ops', g') →
    ∃ K, ops' = K ++ ops ∧ g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧
      (∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x = r ∨ x ∈ flattenNeed ned ∨ (g.re ≤ x ∧ x < g'.re)) ∧
      (∀ x ∈ K.filterMap Opt.aliasDst, x ∈ flattenNeed ned ∨ (g.re ≤ x ∧ x < g'.re)) ∧
      (∀ x ∈ flattenNeed ned, x ∈ K.filterMap Opt.aliasDst)

/-- The case of a cell, for the register `d` that holds it. -/
theorem kernBoth_stat {h t : Need} {kh kt : Nat → List Pole → CM TM (List Pole)} (hh : KernStat h kh)
    (ht : KernStat t kt) (r d : Nat) (ops : List Pole) (g g' : Gen TM) (ops' : List Pole)
    (hk : kernBoth r d kh kt ops g = some (ops', g')) :
    ∃ K, ops' = K ++ ops ∧ g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧
      (∀ p ∈ K, ∀ x ∈ Opt.poleRegs p,
        x = r ∨ x = d ∨ x ∈ flattenNeed h ∨ x ∈ flattenNeed t ∨ (g.re ≤ x ∧ x < g'.re)) ∧
      (∀ x ∈ K.filterMap Opt.aliasDst, x = d ∨ x ∈ flattenNeed h ∨ x ∈ flattenNeed t ∨ (g.re ≤ x ∧ x < g'.re)) ∧
      (∀ x, x = d ∨ x ∈ flattenNeed h ∨ x ∈ flattenNeed t → x ∈ K.filterMap Opt.aliasDst) := by
  unfold kernBoth at hk
  obtain ⟨rt, g1, e1, hk⟩ := bindC_some hk
  have e1' : some (g.re, { g with re := g.re + 1 }) = some (rt, g1) := e1
  cases e1'
  obtain ⟨opsT, g2, eT, hk⟩ := bindC_some hk
  obtain ⟨Kt, hoT, hg2, hre2, hregT, hdstT, hcovT⟩ := ht g.re ops _ g2 opsT eT
  subst hoT
  rw [ite_ops] at hk
  obtain ⟨rh, g3, e3, hk⟩ := bindC_some hk
  have e3' : some (g2.re, { g2 with re := g2.re + 1 }) = some (rh, g3) := e3
  cases e3'
  obtain ⟨opsH, g4, eH, hk⟩ := bindC_some hk
  have hre2' : g.re + 1 ≤ g2.re := hre2
  obtain ⟨Kh, hoH, hg4, hre4, hregH, hdstH, hcovH⟩ := hh g2.re _ _ g4 opsH eH
  subst hoH
  rw [ite_ops] at hk
  have hre4' : g2.re + 1 ≤ g4.re := hre4
  by_cases hrd : r = d
  · rw [if_pos hrd] at hk; simp [crashM] at hk
  · rw [if_neg hrd] at hk
    have hk' : some (Pole.mov r d :: Pole.cel d :: (partOps (Pole.hed d g2.re) Kh ++
        (partOps (Pole.tal d g.re) Kt ++ ops)), g4) = some (ops', g') := hk
    cases hk'
    refine ⟨Pole.mov r d :: Pole.cel d :: (partOps (Pole.hed d g2.re) Kh ++ partOps (Pole.tal d g.re) Kt),
      by simp [List.append_assoc], by rw [hg4, hg2], by omega, ?_, ?_, ?_⟩
    · intro p hp x hx
      simp only [List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | rfl | hp | hp
      · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
        exact Or.inr (Or.inl hx)
      · rcases mem_partOps hp with rfl | hp
        · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
        · rcases hregH p hp x hx with h1 | h1 | h1
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
          · exact Or.inr (Or.inr (Or.inl h1))
          · have : g2.re + 1 ≤ x := h1.1
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h1.2⟩)))
      · rcases mem_partOps hp with rfl | hp
        · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
        · rcases hregT p hp x hx with h1 | h1 | h1
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
          · have : g.re + 1 ≤ x := h1.1
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    · intro x hx
      obtain ⟨p, hp, hpd⟩ := mem_dst.1 hx
      simp only [List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | rfl | hp | hp
      · simp only [Opt.aliasDst, Option.some.injEq] at hpd
        exact Or.inl hpd.symm
      · simp [Opt.aliasDst] at hpd
      · rcases mem_partOps hp with rfl | hp
        · simp only [Opt.aliasDst, Option.some.injEq] at hpd
          exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
        · rcases hdstH x (mem_dst.2 ⟨p, hp, hpd⟩) with h1 | h1
          · exact Or.inr (Or.inl h1)
          · have : g2.re + 1 ≤ x := h1.1
            exact Or.inr (Or.inr (Or.inr ⟨by omega, h1.2⟩))
      · rcases mem_partOps hp with rfl | hp
        · simp only [Opt.aliasDst, Option.some.injEq] at hpd
          exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
        · rcases hdstT x (mem_dst.2 ⟨p, hp, hpd⟩) with h1 | h1
          · exact Or.inr (Or.inr (Or.inl h1))
          · have : g.re + 1 ≤ x := h1.1
            exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · intro x hx
      rcases hx with rfl | hx | hx
      · exact mem_dst.2 ⟨Pole.mov r x, by simp, rfl⟩
      · obtain ⟨p, hp, hpd⟩ := mem_dst.1 (hcovH x hx)
        exact mem_dst.2 ⟨p, by
          simp only [List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr (Or.inl (mem_partOps_of_mem _ hp))), hpd⟩
      · obtain ⟨p, hp, hpd⟩ := mem_dst.1 (hcovT x hx)
        exact mem_dst.2 ⟨p, by
          simp only [List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr (Or.inr (mem_partOps_of_mem _ hp))), hpd⟩

/-- **The ops of `+kern-need`, read off**: they define every register of the need; beside the source they name
registers of the need and new registers only. -/
theorem kernLoop_stat : ∀ (ned : Need), KernStat ned (fun r ops => kernLoop r ned ops)
  | Need.none => by
    intro r ops g g' ops' h
    simp only [kernLoop] at h
    have h' : some (ops, g) = some (ops', g') := h
    cases h'
    exact ⟨[], rfl, rfl, Nat.le_refl _, fun p hp => (by cases hp), fun x hx => (by cases hx),
      fun x hx => (by cases hx)⟩
  | Need.this d => by
    intro r ops g g' ops' h
    simp only [kernLoop] at h
    by_cases hrd : r = d
    · rw [if_pos hrd] at h; simp [crashM] at h
    · rw [if_neg hrd] at h
      have h' : some (Pole.mov r d :: ops, g) = some (ops', g') := h
      cases h'
      refine ⟨[Pole.mov r d], rfl, rfl, Nat.le_refl _, ?_, ?_, ?_⟩
      · intro p hp x hx
        simp only [List.mem_singleton] at hp
        subst hp
        simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by simp [flattenNeed]))
      · intro x hx
        have hx' : x = d := by simpa [Opt.aliasDst] using hx
        exact Or.inl (by simp [flattenNeed, hx'])
      · intro x hx
        have hx' : x = d := by simpa [flattenNeed] using hx
        simp [Opt.aliasDst, hx']
  | Need.pair p q => by
    intro r ops g g' ops' h
    simp only [kernLoop] at h
    obtain ⟨rn, g0, e0, h⟩ := bindC_some h
    have e0' : some (g.re, { g with re := g.re + 1 }) = some (rn, g0) := e0
    cases e0'
    obtain ⟨K, hops, hg, hre, hreg, hdst, hcov⟩ := kernBoth_stat (kernLoop_stat p) (kernLoop_stat q) r g.re ops _
      g' ops' h
    have hre' : g.re + 1 ≤ g'.re := hre
    refine ⟨K, hops, by rw [hg], by omega, ?_, ?_, ?_⟩
    · intro p' hp x hx
      rcases hreg p' hp x hx with h1 | h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inl (by simp [flattenNeed, h1]))
      · exact Or.inr (Or.inl (by simp [flattenNeed, h1]))
      · have : g.re + 1 ≤ x := h1.1
        exact Or.inr (Or.inr ⟨by omega, h1.2⟩)
    · intro x hx
      rcases hdst x hx with h1 | h1 | h1 | h1
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl (by simp [flattenNeed, h1])
      · exact Or.inl (by simp [flattenNeed, h1])
      · have : g.re + 1 ≤ x := h1.1
        exact Or.inr ⟨by omega, h1.2⟩
    · intro x hx
      have hx' : x ∈ flattenNeed p ∨ x ∈ flattenNeed q := by simpa [flattenNeed] using hx
      exact hcov x (Or.inr hx')
  | Need.both d hh t => by
    intro r ops g g' ops' h
    simp only [kernLoop] at h
    obtain ⟨K, hops, hg, hre, hreg, hdst, hcov⟩ := kernBoth_stat (kernLoop_stat hh) (kernLoop_stat t) r d ops g
      g' ops' h
    refine ⟨K, hops, hg, hre, ?_, ?_, ?_⟩
    · intro p' hp x hx
      rcases hreg p' hp x hx with h1 | h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl (by simp [flattenNeed, h1]))
      · exact Or.inr (Or.inl (by simp [flattenNeed, h1]))
      · exact Or.inr (Or.inl (by simp [flattenNeed, h1]))
      · exact Or.inr (Or.inr h1)
    · intro x hx
      rcases hdst x hx with h1 | h1 | h1 | h1
      · exact Or.inl (by simp [flattenNeed, h1])
      · exact Or.inl (by simp [flattenNeed, h1])
      · exact Or.inl (by simp [flattenNeed, h1])
      · exact Or.inr h1
    · intro x hx
      have hx' : x = d ∨ x ∈ flattenNeed hh ∨ x ∈ flattenNeed t := by simpa [flattenNeed] using hx
      exact hcov x hx'

/-! ## 2. What a walk of `+kern` leaves, at the ops level -/

/-- **What a walk of `+kern` with the register `r` over the requests `L` leaves**, from `g` to `g'`: the ops
`K x` in front of each block `x`, none where `L` has no request.

* `cond_old`, `pnew`: the old proxies stay; a new proxy is a new register that reads `r`, with the tag of a block.
* `names`: an op at `x` names `r`, a register of a request of `L` at `x`, or a new register, which if it is a
  proxy has the tag of `x`.
* `dst`: an op at `x` defines a new register that is no proxy, or a register of a request of `L` at `x`.
* `cov`: every register of a request of `L` is defined by an op at the block of the request. -/
structure WS (r : Nat) (g g' : Gen TM) (L : List Req) (K : Nat → List Pole) : Prop where
  prep : Prep K g { g' with cond := g.cond }
  cond_old : ∀ k, k < g.re → HoonMap.get g'.cond k = HoonMap.get g.cond k
  pnew : ∀ k e, HoonMap.get g'.cond k = some e →
    HoonMap.get g.cond k = some e ∨ (g.re ≤ k ∧ k < g'.re ∧ e.1 = r ∧ ∃ q ∈ L, HoonMap.get g.tags q.o = some e.2)
  nil : ∀ x, (∀ q ∈ L, q.o ≠ x) → K x = []
  names : ∀ x, ∀ p ∈ K x, ∀ k ∈ Opt.poleRegs p, k = r ∨ (∃ q ∈ L, q.o = x ∧ k ∈ flattenNeed q.sur.ned) ∨
    (g.re ≤ k ∧ k < g'.re ∧ ∀ e, HoonMap.get g'.cond k = some e → HoonMap.get g.tags x = some e.2)
  dst : ∀ x, ∀ d ∈ (K x).filterMap Opt.aliasDst,
    (g.re ≤ d ∧ d < g'.re ∧ HoonMap.get g'.cond d = none) ∨ ∃ q ∈ L, q.o = x ∧ d ∈ flattenNeed q.sur.ned
  cov : ∀ q ∈ L, ∀ d ∈ flattenNeed q.sur.ned, d ∈ (K q.o).filterMap Opt.aliasDst

namespace WS

variable {r : Nat} {g g' : Gen TM} {L : List Req} {K : Nat → List Pole}

theorem re_le (w : WS r g g' L K) : g.re ≤ g'.re := w.prep.re_le
theorem drop (w : WS r g g' L K) : g'.drop = g.drop := by
  have := congrArg Gen.drop w.prep.rest; exact this
theorem tags (w : WS r g g' L K) : g'.tags = g.tags := by
  have := congrArg Gen.tags w.prep.rest; exact this
theorem bo (w : WS r g g' L K) : g'.bo = g.bo := by
  have := congrArg Gen.bo w.prep.rest; exact this
theorem id (w : WS r g g' L K) : g'.id = g.id := by
  have := congrArg Gen.id w.prep.rest; exact this
theorem blocks (w : WS r g g' L K) (x : Nat) :
    HoonMap.get g'.blocks x = (HoonMap.get g.blocks x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩ :=
  w.prep.blocks x
/-- The proxies stay below `re-gen`. -/
theorem ck (w : WS r g g' L K) (h : ∀ k e, HoonMap.get g.cond k = some e → k < g.re) :
    ∀ k e, HoonMap.get g'.cond k = some e → k < g'.re := by
  intro k e hk
  rcases w.pnew k e hk with h1 | h1
  · exact Nat.lt_of_lt_of_le (h k e h1) w.re_le
  · exact h1.2.1

end WS

theorem WS.none (r : Nat) (g : Gen TM) : WS r g g [] (fun _ => []) :=
  ⟨Prep.refl g, fun _ _ => rfl, fun _ _ h => Or.inl h, fun _ _ => rfl, fun _ p hp => (by cases hp),
    fun _ d hd => (by cases hd), fun q hq => (by cases hq)⟩

/-- Two walks one after the other. -/
theorem WS.append {r : Nat} {g g1 g2 : Gen TM} {L1 L2 : List Req} {K1 K2 : Nat → List Pole}
    (h1 : WS r g g1 L1 K1) (h2 : WS r g1 g2 L2 K2) : WS r g g2 (L1 ++ L2) (fun x => K2 x ++ K1 x) := by
  have hre1 := h1.re_le
  have hre2 := h2.re_le
  refine ⟨h1.prep.trans (h2.prep.recond g.cond), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [h2.cond_old k (by omega), h1.cond_old k hk]
  · intro k e hk
    rcases h2.pnew k e hk with h | ⟨a, b, c, q, hq, hx⟩
    · rcases h1.pnew k e h with h' | ⟨a, b, c, q, hq, hx⟩
      · exact Or.inl h'
      · exact Or.inr ⟨a, by omega, c, q, List.mem_append_left _ hq, hx⟩
    · exact Or.inr ⟨by omega, b, c, q, List.mem_append_right _ hq, by rw [← h1.tags]; exact hx⟩
  · intro x hx
    rw [h1.nil x (fun q hq => hx q (List.mem_append_left _ hq)),
      h2.nil x (fun q hq => hx q (List.mem_append_right _ hq))]
    rfl
  · intro x p hp k hk
    rcases List.mem_append.1 hp with hp | hp
    · rcases h2.names x p hp k hk with h | ⟨q, hq, h⟩ | ⟨a, b, c⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨q, List.mem_append_right _ hq, h⟩)
      · exact Or.inr (Or.inr ⟨by omega, b, fun e he => by rw [← h1.tags]; exact c e he⟩)
    · rcases h1.names x p hp k hk with h | ⟨q, hq, h⟩ | ⟨a, b, c⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨q, List.mem_append_left _ hq, h⟩)
      · exact Or.inr (Or.inr ⟨a, by omega, fun e he => c e (by rw [← h2.cond_old k b]; exact he)⟩)
  · intro x d hd
    rw [List.filterMap_append] at hd
    rcases List.mem_append.1 hd with hd | hd
    · rcases h2.dst x d hd with ⟨a, b, c⟩ | ⟨q, hq, h⟩
      · exact Or.inl ⟨by omega, b, c⟩
      · exact Or.inr ⟨q, List.mem_append_right _ hq, h⟩
    · rcases h1.dst x d hd with ⟨a, b, c⟩ | ⟨q, hq, h⟩
      · exact Or.inl ⟨a, by omega, by rw [h2.cond_old d b]; exact c⟩
      · exact Or.inr ⟨q, List.mem_append_left _ hq, h⟩
  · intro q hq d hd
    rw [List.filterMap_append]
    rcases List.mem_append.1 hq with hq | hq
    · exact List.mem_append_right _ (h1.cov q hq d hd)
    · exact List.mem_append_left _ (h2.cov q hq d hd)

/-! ## 3. The gate, the walk, `+kern` -/

/-- What a gate must leave at one entry, in a state that emits code and whose proxies are below `re-gen`. -/
def GateS (r : Nat) (v : Noun) (f : Nat → Sure LS → CM TM Unit) : Prop :=
  ∀ (o : Nat) (sur : Sure LS) (g g' : Gen TM), f o sur g = some ((), g') → g.drop = false →
    (∀ k e, HoonMap.get g.cond k = some e → k < g.re) → ∃ K, WS r g g' [⟨o, sur, v⟩] K

mutual
/-- `+walk-lazy` with a gate that has `GateS`. -/
theorem walk_ws {r : Nat} {v : Noun} {f : Nat → Sure LS → CM TM Unit} (hf : GateS r v f) :
    ∀ (o : Nat) (l : Lazy LS) (g g' : Gen TM), walkLazy f o l g = some ((), g') → g.drop = false →
    (∀ k e, HoonMap.get g.cond k = some e → k < g.re) → ∃ K, WS r g g' (about v o l) K
  | o, mk s fk bd, g, g', h, hd, hck => by
    have ha : about v o (mk s fk bd) = [⟨o, s, v⟩] ++ (aboutForks v fk ++ aboutBonds v bd) := by
      simp only [about]; rfl
    rw [ha]
    simp only [walkLazy] at h
    obtain ⟨u, g1, h1, h⟩ := bindC_some h
    obtain ⟨K1, w1⟩ := hf o s g g1 h1 hd hck
    by_cases hc : (fk.isEmpty && bd.isEmpty) = true
    · rw [if_pos hc] at h
      have h' : some ((), g1) = some ((), g') := h
      cases h'
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨K1, by simpa [aboutForks, aboutBonds] using w1⟩
    · rw [if_neg hc] at h
      obtain ⟨u2, g2, h2, h3⟩ := bindC_some h
      obtain ⟨K2, w2⟩ := walkForks_ws hf fk g1 g2 h2 (by rw [w1.drop]; exact hd) (w1.ck hck)
      obtain ⟨K3, w3⟩ := walkBonds_ws hf bd g2 g' h3 (by rw [w2.drop, w1.drop]; exact hd) (w2.ck (w1.ck hck))
      exact ⟨_, w1.append (w2.append w3)⟩
theorem walkForks_ws {r : Nat} {v : Noun} {f : Nat → Sure LS → CM TM Unit} (hf : GateS r v f) :
    ∀ (fk : List ((Nat × Lazy LS) × (Nat × Lazy LS))) (g g' : Gen TM),
    walkForks f fk g = some ((), g') → g.drop = false →
    (∀ k e, HoonMap.get g.cond k = some e → k < g.re) → ∃ K, WS r g g' (aboutForks v fk) K
  | [], g, g', h, _, _ => by
    simp only [walkForks] at h
    have h' : some ((), g) = some ((), g') := h
    cases h'
    exact ⟨_, by simpa [aboutForks] using WS.none r g⟩
  | ((oy, y), (on, n)) :: rest, g, g', h, hd, hck => by
    have ha : aboutForks v (((oy, y), (on, n)) :: rest) =
        (about v oy y ++ about v on n) ++ aboutForks v rest := by simp only [aboutForks]
    rw [ha]
    simp only [walkForks] at h
    obtain ⟨u1, g1, h1, h⟩ := bindC_some h
    obtain ⟨u2, g2, h2, h3⟩ := bindC_some h
    obtain ⟨K1, w1⟩ := walk_ws hf oy y g g1 h1 hd hck
    obtain ⟨K2, w2⟩ := walk_ws hf on n g1 g2 h2 (by rw [w1.drop]; exact hd) (w1.ck hck)
    obtain ⟨K3, w3⟩ := walkForks_ws hf rest g2 g' h3 (by rw [w2.drop, w1.drop]; exact hd) (w2.ck (w1.ck hck))
    exact ⟨_, (w1.append w2).append w3⟩
theorem walkBonds_ws {r : Nat} {v : Noun} {f : Nat → Sure LS → CM TM Unit} (hf : GateS r v f) :
    ∀ (bd : List (Nat × Lazy LS)) (g g' : Gen TM), walkBonds f bd g = some ((), g') → g.drop = false →
    (∀ k e, HoonMap.get g.cond k = some e → k < g.re) → ∃ K, WS r g g' (aboutBonds v bd) K
  | [], g, g', h, _, _ => by
    simp only [walkBonds] at h
    have h' : some ((), g) = some ((), g') := h
    cases h'
    exact ⟨_, by simpa [aboutBonds] using WS.none r g⟩
  | (o, l) :: rest, g, g', h, hd, hck => by
    have ha : aboutBonds v ((o, l) :: rest) = about v o l ++ aboutBonds v rest := by simp only [aboutBonds]
    rw [ha]
    simp only [walkBonds] at h
    obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
    obtain ⟨K1, w1⟩ := walk_ws hf o l g g1 h1 hd hck
    obtain ⟨K2, w2⟩ := walkBonds_ws hf rest g1 g' h2 (by rw [w1.drop]; exact hd) (w1.ck hck)
    exact ⟨_, w1.append w2⟩
end

/-- **The gate of `+kern` at one entry, read off**: the ops of `+kern-need` in front of the block of the entry,
from `r` or, in a block other than `o`, from a new proxy of `r` with the tag of the block. -/
theorem kern_gate_stat (r o : Nat) (v : Noun) : GateS r v (kernGate r o) := by
  intro oL sur g g' h hd hck
  unfold kernGate at h
  obtain ⟨ned', g1, h1, h⟩ := bindC_some h
  rw [sureRequireLook_eq] at h1
  obtain ⟨hg1, hre1, ⟨F, hperm, _, hFr⟩, _⟩ := lookFold_sem _ _ g g1 ned' h1
  have hd1 : g1.drop = false := by rw [hg1]; exact hd
  have hc1 : g1.cond = g.cond := by rw [hg1]
  have ht1 : g1.tags = g.tags := by rw [hg1]
  have hnone : ∀ x, g.re ≤ x → HoonMap.get g.cond x = none := by
    intro x hx
    cases e : HoonMap.get g.cond x with
    | none => rfl
    | some e' => have := hck x e' e; omega
  -- the registers of the need that `+sure-require-look` gives: those of the request, and new ones
  have hned : ∀ x, x ∈ flattenNeed ned' ↔ x ∈ flattenNeed sur.ned ∨ x ∈ F := by
    intro x; rw [hperm.mem_iff, List.mem_append]
  by_cases hne : ned' = Need.none
  · rw [if_pos hne] at h
    have hgg : g1 = g' := by
      have h' : some ((), g1) = some ((), g') := h
      cases h'; rfl
    subst hgg
    subst hne
    have hg' : ({ g1 with cond := g.cond } : Gen TM) = g1 := by rw [← hc1]
    refine ⟨fun _ => [], by rw [hg', hg1]; exact Prep.re g _ hre1, fun _ _ => by rw [hc1],
      fun _ _ h => Or.inl (by rw [hc1] at h; exact h), fun _ _ => rfl, fun _ p hp => (by cases hp),
      fun _ d hd' => (by cases hd'), ?_⟩
    intro q hq d hdq
    rw [List.mem_singleton] at hq
    subst hq
    have := (hned d).2 (Or.inl hdq)
    simp [flattenNeed] at this
  · rw [if_neg hne] at h
    obtain ⟨src, g2, h2, h⟩ := bindC_some h
    rw [if_neg (by simp [noSoft])] at h
    obtain ⟨ops, g3, h3, h4⟩ := bindC_some h
    -- the source: `r`, or a proxy of it
    have hsrc : g2 = { g1 with re := g2.re, cond := g2.cond } ∧ g1.re ≤ g2.re ∧
        (∀ k, k < g1.re → HoonMap.get g2.cond k = HoonMap.get g.cond k) ∧
        (∀ k e, HoonMap.get g2.cond k = some e → HoonMap.get g.cond k = some e ∨
          (k = g1.re ∧ g2.re = g1.re + 1 ∧ e.1 = r ∧ HoonMap.get g.tags oL = some e.2)) ∧
        (src = r ∨ (src = g1.re ∧ g2.re = g1.re + 1)) := by
      by_cases ho : oL = o
      · rw [if_pos ho] at h2
        have h2' : some (r, g1) = some (src, g2) := h2
        cases h2'
        exact ⟨rfl, Nat.le_refl _, fun k _ => by rw [hc1], fun k e hk => Or.inl (by rw [hc1] at hk; exact hk),
          Or.inl rfl⟩
      · rw [if_neg ho] at h2
        have h2' : (if g1.drop = true then some (g1.re, ({ g1 with re := g1.re + 1 } : Gen TM)) else
            (HoonMap.get g1.tags oL).map fun tag =>
              (g1.re, ({ g1 with re := g1.re + 1, cond := HoonMap.put g1.cond g1.re (r, tag) } : Gen TM))) =
            some (src, g2) := h2
        rw [if_neg (by rw [hd1]; simp)] at h2'
        cases htag : HoonMap.get g1.tags oL with
        | none => rw [htag] at h2'; cases h2'
        | some tag =>
          rw [htag] at h2'
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2'
          obtain ⟨rfl, rfl⟩ := h2'
          refine ⟨rfl, Nat.le_succ _, fun k hk => ?_, fun k e hk => ?_, Or.inr ⟨rfl, rfl⟩⟩
          · show HoonMap.get (HoonMap.put g1.cond g1.re (r, tag)) k = _
            rw [HoonMap.get_put, if_neg (by omega), hc1]
          · have hk' : HoonMap.get (HoonMap.put g1.cond g1.re (r, tag)) k = some e := hk
            rw [HoonMap.get_put] at hk'
            by_cases hkk : k = g1.re
            · rw [if_pos hkk] at hk'
              cases hk'
              exact Or.inr ⟨hkk, rfl, rfl, by rw [← ht1]; exact htag⟩
            · rw [if_neg hkk, hc1] at hk'
              exact Or.inl hk'
    obtain ⟨hg2, hre2, hco, hcn, hsrc⟩ := hsrc
    have hd2 : g2.drop = false := by rw [hg2]; exact hd1
    obtain ⟨K, hops, hg3, hre3, hregK, hdstK, hcovK⟩ := kernLoop_stat ned' src [] g2 g3 ops h3
    have hops' : ops = K := by rw [hops, List.append_nil]
    subst hops'
    have hd3 : g3.drop = false := by rw [hg3]; exact hd2
    have hP4 := prep_addOps g3 g' oL ops hd3 h4
    have hc4 : g'.cond = g2.cond := by
      have e4 : g'.cond = g3.cond := by rw [hP4.rest]
      rw [e4, hg3]
    have hre4 : g3.re ≤ g'.re := hP4.re_le
    have heq3 : ({ g3 with cond := g.cond } : Gen TM) = { g with re := g3.re } := by
      rw [hg3]
      show ({ g2 with re := g3.re, cond := g.cond } : Gen TM) = _
      rw [hg2]
      show ({ g1 with re := g3.re, cond := g.cond } : Gen TM) = _
      rw [hg1]
    have hPre : Prep (fun _ => []) g { g3 with cond := g.cond } := by
      rw [heq3]; exact Prep.re g _ (by omega)
    -- a proxy of the state after: an old one, or the one made here
    have hkey : ∀ k e, HoonMap.get g'.cond k = some e → HoonMap.get g.cond k = some e ∨
        (k = g1.re ∧ g2.re = g1.re + 1 ∧ e.1 = r ∧ HoonMap.get g.tags oL = some e.2) := fun k e hk => by
      rw [hc4] at hk; exact hcn k e hk
    have hfresh : ∀ k, g2.re ≤ k → HoonMap.get g'.cond k = none := by
      intro k hk
      cases e : HoonMap.get g'.cond k with
      | none => rfl
      | some e' =>
        rcases hkey k e' e with h' | h'
        · have := hck k e' h'; omega
        · omega
    have hat : ∀ x p, p ∈ at1 oL ops x → x = oL ∧ p ∈ ops := by
      intro x p hp
      unfold at1 at hp
      split at hp
      · rename_i hx; exact ⟨hx, hp⟩
      · cases hp
    refine ⟨at1 oL ops, (hPre.trans (hP4.recond g.cond)).of_eq (fun x => by simp [at1]), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hc4, hco k (by omega)]
    · intro k e hk
      rcases hkey k e hk with h' | ⟨a, b, c, t⟩
      · exact Or.inl h'
      · exact Or.inr ⟨by omega, by omega, c, ⟨oL, sur, v⟩, List.mem_singleton.2 rfl, t⟩
    · intro x hx
      have hxo : x ≠ oL := fun e => hx ⟨oL, sur, v⟩ (by simp) e.symm
      simp [at1, hxo]
    · intro x p hp k hk
      obtain ⟨rfl, hp2⟩ := hat x p hp
      rcases hregK p hp2 k hk with h' | h' | h'
      · rcases hsrc with hs | ⟨hs, hs2⟩
        · exact Or.inl (h'.trans hs)
        · refine Or.inr (Or.inr ⟨by omega, by omega, fun e he => ?_⟩)
          rcases hkey k e he with h'' | ⟨_, _, _, t⟩
          · have := hck k e h''; omega
          · exact t
      · rcases (hned k).1 h' with h'' | h''
        · exact Or.inr (Or.inl ⟨⟨x, sur, v⟩, by simp, rfl, h''⟩)
        · have := hFr k h''
          refine Or.inr (Or.inr ⟨this.1, by omega, fun e he => ?_⟩)
          rcases hkey k e he with h3' | ⟨h3', _⟩
          · have := hck k e h3'; omega
          · omega
      · refine Or.inr (Or.inr ⟨by omega, by omega, fun e he => ?_⟩)
        rw [hfresh k h'.1] at he; cases he
    · intro x d hd'
      obtain ⟨p, hp, hpd⟩ := mem_dst.1 hd'
      obtain ⟨rfl, hp2⟩ := hat x p hp
      rcases hdstK d (mem_dst.2 ⟨p, hp2, hpd⟩) with h' | h'
      · rcases (hned d).1 h' with h'' | h''
        · exact Or.inr ⟨⟨x, sur, v⟩, by simp, rfl, h''⟩
        · have := hFr d h''
          refine Or.inl ⟨this.1, by omega, ?_⟩
          rw [hc4, hco d this.2]
          exact hnone d this.1
      · exact Or.inl ⟨by omega, by omega, hfresh d h'.1⟩
    · intro q hq d hdq
      rw [List.mem_singleton] at hq
      subst hq
      have e : at1 oL ops oL = ops := by simp [at1]
      show d ∈ (at1 oL ops oL).filterMap Opt.aliasDst
      rw [e]
      exact hcovK d ((hned d).2 (Or.inl hdq))

/-- **`+kern`, read off**: the register is `re-gen`, and the walk leaves `WS` for the requests of the need. -/
theorem blockDefs_prep (b : Blob) (K : List Pole) (d : Nat) :
    d ∈ Opt.blockDefs (⟨b.par, K ++ b.body, b.fin⟩ : Blob) ↔ d ∈ Opt.blockDefs b ∨ d ∈ K.filterMap Opt.aliasDst := by
  simp only [Opt.blockDefs, List.filterMap_append, List.mem_append]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

theorem blobRegs_prep (b : Blob) (K : List Pole) (k : Nat) :
    k ∈ blobRegs (⟨b.par, K ++ b.body, b.fin⟩ : Blob) ↔ k ∈ blobRegs b ∨ ∃ p ∈ K, k ∈ Opt.poleRegs p := by
  simp only [blobRegs, List.flatMap_append, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | (h | h) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
  · rintro ((h | h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (Or.inl h))

theorem kern_stat {g g' : Gen TM} {o r : Nat} {lz : Lazy LS} (hk : kern o lz g = some (r, g'))
    (hd : g.drop = false) (hck : ∀ k e, HoonMap.get g.cond k = some e → k < g.re) :
    r = g.re ∧ ∃ K, WS g.re { g with re := g.re + 1 } g' (about (A 0) o lz) K := by
  unfold kern at hk
  obtain ⟨r', g1, e1, hk⟩ := bindC_some hk
  have e1' : some (g.re, { g with re := g.re + 1 }) = some (r', g1) := e1
  cases e1'
  have hk2 : (if ({ g with re := g.re + 1 } : Gen TM).drop = true then (pure g.re : CM TM Nat) else
      (walkLazy (kernGate g.re o) o lz >>= fun _ => pure g.re)) { g with re := g.re + 1 } = some (r, g') := hk
  rw [if_neg (by show ¬ g.drop = true; rw [hd]; simp)] at hk2
  obtain ⟨u, g2, hw, hp⟩ := bindC_some hk2
  have hp' : some (g.re, g2) = some (r, g') := hp
  cases hp'
  exact ⟨rfl, walk_ws (kern_gate_stat g.re o (A 0)) o lz _ _ hw hd
    (fun k e h => show k < g.re + 1 from Nat.lt_succ_of_lt (hck k e h))⟩

/-! ## 4. `+kern` after a segment -/

/-- **Ops in front of blocks**: a register requested at a block may now be defined by the ops put in front of
it. -/
theorem DefTo.prep {bl bl' : TM Blob} {K : Nat → List Pole} {R R' : Nat → Nat → Prop} {Stop : Nat → Prop}
    {d x : Nat}
    (hP : ∀ o, HoonMap.get bl' o = (HoonMap.get bl o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩)
    (hR : ∀ y, R y d → R' y d ∨ d ∈ (K y).filterMap Opt.aliasDst) (h : DefTo bl R Stop d x) :
    DefTo bl' R' Stop d x := by
  induction h with
  | @here x b hb hd =>
    refine DefTo.here (b := ⟨b.par, K x ++ b.body, b.fin⟩) (by rw [hP, hb]; rfl) ?_
    rcases hd with hd | hd
    · exact Or.inl ((blockDefs_prep b (K x) d).2 (Or.inl hd))
    · rcases hR x hd with h | h
      · exact Or.inr h
      · exact Or.inl ((blockDefs_prep b (K x) d).2 (Or.inr h))
  | @step x b hb hs _ ih =>
    exact DefTo.step (b := ⟨b.par, K x ++ b.body, b.fin⟩) (by rw [hP, hb]; rfl) hs ih

/-- **Ops in front of blocks of a segment.**  The ops `K x` are put in front of the block `x`, a new block or a
block the step may change (`hKo`).  They name new registers and registers of `Reg`, none a proxy (`hnames`).  A
register to account for that the ops at a block define was requested there (`hdst`).  A request of before for
such a register stays, or the ops at its block define the register (`hcov`); a request of after was a request of
before (`hR'`).  No head is a target when a register is accounted for (`hhd`). -/
theorem StructP.prep {sa sb : GenSf TM} {gc : Gen TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat}
    {Hd : Nat → Prop} {R R' : Nat → Nat → Prop} {O : Nat → Prop} {K : Nat → List Pole} (hokb : StOK sb)
    (S : StructP sa.g sb.g Ent Reg Sur tgt region Hd R O) (P : Prep K sb.g gc)
    (hKo : ∀ x, K x ≠ [] → sa.g.bo ≤ x ∨ Ent x)
    (hnames : ∀ x, ∀ p ∈ K x, ∀ k ∈ Opt.poleRegs p, HoonMap.get sb.g.cond k = none ∧ (sa.g.re ≤ k ∨ Reg k))
    (hdst : ∀ x, ∀ d ∈ (K x).filterMap Opt.aliasDst, O d → R x d)
    (hcov : ∀ x d, O d → R x d → R' x d ∨ d ∈ (K x).filterMap Opt.aliasDst)
    (hR' : ∀ x d, O d → R' x d → R x d)
    (hhd : ∀ d, O d → ∀ h, Hd h → ¬ tgt h) :
    StructP sa.g gc Ent Reg Sur tgt region Hd R' O := by
  obtain ⟨M, G⟩ := S.spine
  have hbl : ∀ x, HoonMap.get gc.blocks x =
      (HoonMap.get sb.g.blocks x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩ := P.blocks
  have hinv : ∀ x b', HoonMap.get gc.blocks x = some b' →
      ∃ b, HoonMap.get sb.g.blocks x = some b ∧ b' = ⟨b.par, K x ++ b.body, b.fin⟩ := by
    intro x b' hb
    rw [hbl] at hb
    cases e : HoonMap.get sb.g.blocks x with
    | none => rw [e] at hb; cases hb
    | some b => rw [e] at hb; exact ⟨b, rfl, (Option.some.inj hb).symm⟩
  have htags : gc.tags = sb.g.tags := by
    have := congrArg Gen.tags P.rest; exact this
  have hbo : gc.bo = sb.g.bo := by
    have := congrArg Gen.bo P.rest; exact this
  have hid : gc.id = sb.g.id := by
    have := congrArg Gen.id P.rest; exact this
  have hcond : gc.cond = sb.g.cond := by
    have := congrArg Gen.cond P.rest; exact this
  have hloc : Loc sb.g gc (fun x => K x ≠ []) (fun _ => False)
      (fun t => ∃ x b, K x ≠ [] ∧ HoonMap.get sb.g.blocks x = some b ∧ t ∈ finTargets b.fin)
      (fun k => (∃ x b, K x ≠ [] ∧ HoonMap.get sb.g.blocks x = some b ∧ k ∈ blobRegs b) ∨
        (sa.g.re ≤ k ∨ Reg k)) :=
    { bo_le := Nat.le_of_eq hbo.symm
      re_le := P.re_le
      id_le := Nat.le_of_eq hid.symm
      tags := fun x _ => by rw [htags]
      raw := fun x _ hE => by
        have hn : K x = [] := Classical.byContradiction hE
        rw [hbl, hn]
        cases HoonMap.get sb.g.blocks x <;> rfl
      edge := fun x b' hb hx t ht => by
        obtain ⟨b, hb0, rfl⟩ := hinv x b' hb
        have := (hokb.lab x b hb0).1
        rcases hx with hx | hx
        · omega
        · exact Or.inr ⟨x, b, hx, hb0, ht⟩
      names := fun x b' hb hx k hk => by
        obtain ⟨b, hb0, rfl⟩ := hinv x b' hb
        have := (hokb.lab x b hb0).1
        have hx' : K x ≠ [] := by
          rcases hx with hx | hx
          · omega
          · exact hx
        rcases (blobRegs_prep b (K x) k).1 hk with hk | ⟨p, hp, hk⟩
        · exact Or.inr (Or.inl ⟨x, b, hx', hb0, hk⟩)
        · exact Or.inr (Or.inr (hnames x p hp k hk).2)
      cond := fun k _ _ => by rw [hcond] }
  refine ⟨?_, ?_, ?_, ?_, M, ?_⟩
  · refine S.loc.trans hloc hKo (fun k h => h.elim) ?_ ?_
    · rintro t ⟨x, b, hx, hb, ht⟩
      exact S.loc.edge x b hb (hKo x hx) t ht
    · rintro k (⟨x, b, hx, hb, hk⟩ | hk)
      · exact S.loc.names x b hb (hKo x hx) k hk
      · exact hk.imp_right Or.inl
  · intro k e hk hn
    rw [hcond] at hk; exact S.cdef k e hk hn
  · intro k e hk hn
    rw [hcond] at hk; exact S.ctag k e hk hn
  · intro x b' hb d hdb hd hr
    obtain ⟨b, hb0, rfl⟩ := hinv x b' hb
    rcases (blockDefs_prep b (K x) d).1 hdb with hdb | hdb
    · exact S.dfr x b hb0 d hdb hd hr
    · obtain ⟨p, hp, hpd⟩ := mem_dst.1 hdb
      rcases (hnames x p hp d (aliasDst_mem hpd)).2 with h | h
      · omega
      · exact (hr h).elim
  · exact
      { new := fun x hx => by rw [hbo]; exact G.new x hx
        ex := fun x hx => by
          have := G.ex x hx
          rw [hbl]
          cases e : HoonMap.get sb.g.blocks x with
          | none => rw [e] at this; cases this
          | some b => rfl
        hd := G.hd
        into := fun x b' hx hb t ht => by
          obtain ⟨b, hb0, rfl⟩ := hinv x b' hb
          exact G.into x b hx hb0 t ht
        closed := fun x b' hx hb t ht => by
          obtain ⟨b, hb0, rfl⟩ := hinv x b' hb
          exact G.closed x b hx hb0 t ht
        side := fun x b' hx hxx hb t ht => by
          obtain ⟨b, hb0, rfl⟩ := hinv x b' hb
          exact G.side x b hx hxx hb0 t ht
        prox := fun x b' hx hb k hk e he => by
          obtain ⟨b, hb0, rfl⟩ := hinv x b' hb
          rw [hcond] at he
          rcases (blobRegs_prep b (K x) k).1 hk with hk | ⟨p, hp, hk⟩
          · exact G.prox x b hx hb0 k hk e he
          · rw [(hnames x p hp k hk).1] at he; cases he
        tags := fun x t hx ht => by rw [htags] at ht; exact G.tags x t hx ht
        dfm := fun d hd h hh => DefTo.prep hbl (fun y hr => hcov y d hd hr) (G.dfm d hd h hh)
        n2 := fun d hd x b' hb hdb => by
          obtain ⟨b, hb0, rfl⟩ := hinv x b' hb
          rcases (blockDefs_prep b (K x) d).1 hdb with hdb | hdb
          · exact G.n2 d hd x b hb0 hdb
          · rcases G.oreq d hd x (hdst x d hdb hd) with h | h
            · exact h
            · exact (G.hd x h).resolve_right (hhd d hd x h)
        oreq := fun d hd x hr => G.oreq d hd x (hR' x d hd hr) }

/-- **Ops in front of blocks keep the static part of a well formed state**, when no register they define is a
proxy. -/
theorem StatOK.prep {g g' : Gen TM} {K : Nat → List Pole} (h : StatOK g) (P : Prep K g g')
    (hK : ∀ x, ∀ d ∈ (K x).filterMap Opt.aliasDst, HoonMap.get g.cond d = none) : StatOK g' := by
  have htags : g'.tags = g.tags := by
    have := congrArg Gen.tags P.rest; exact this
  have hbo : g'.bo = g.bo := by
    have := congrArg Gen.bo P.rest; exact this
  have hid : g'.id = g.id := by
    have := congrArg Gen.id P.rest; exact this
  have hcond : g'.cond = g.cond := by
    have := congrArg Gen.cond P.rest; exact this
  refine ⟨fun x b' hb k hk => ?_, fun k e hk => by rw [hcond] at hk ⊢; exact h.prox2 k e hk,
    fun o t ht => by rw [htags] at ht; rw [hbo]; exact h.taglab o t ht,
    fun o t ht => by rw [htags] at ht; rw [hid]; exact h.tagb o t ht,
    fun k e hk => by rw [hcond] at hk; rw [hid]; exact h.tagc k e hk⟩
  rw [P.blocks] at hb
  cases e : HoonMap.get g.blocks x with
  | none => rw [e] at hb; cases hb
  | some b =>
    rw [e] at hb
    have hb' : b' = ⟨b.par, K x ++ b.body, b.fin⟩ := (Option.some.inj hb).symm
    subst hb'
    rw [hcond]
    rcases List.mem_append.1 hk with hk | hk
    · rcases (blockDefs_prep b (K x) k).1 hk with hk | hk
      · exact h.prox x b e k (List.mem_append_left _ hk)
      · exact hK x k hk
    · exact h.prox x b e k (List.mem_append_right _ hk)

/-- **`+kern` after a segment whose head `o` has the need `lz` pending.**  The segment is the same set of blocks.
The requests of `lz` are gone: the ops of `+kern` define their registers in the blocks where they were requested.
The one request left of it is the new register `r` at the head, and `r` is accounted for (a proxy that `+kern`
makes for an entry block outside the region reads it).

`Rr` are other requests, `hent`: the entries of `lz` are in new blocks or in blocks the step may change;
`hregs`, `hncond`: the registers of `lz` are below `re-gen`, allowed for the step, and no proxies. -/
theorem StructP.kern {sa sb : GenSf TM} {gc : Gen TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat}
    {Rr : Nat → Nat → Prop} {O : Nat → Prop} {o r : Nat} {lz : Lazy LS} (hoka : StOK sa) (hokb : StOK sb)
    (S : StructP sa.g sb.g Ent Reg Sur tgt region (· = o)
      (fun x d => (∃ q ∈ about (A 0) o lz, q.o = x ∧ d ∈ flattenNeed q.sur.ned) ∨ Rr x d) O)
    (hk : kern o lz sb.g = some (r, gc)) (ho : sa.g.bo ≤ o) (htgt : ∀ t, tgt t → t < sa.g.bo)
    (hent : ∀ q ∈ entries (A 0) lz, sa.g.bo ≤ q.o ∨ Ent q.o)
    (hregs : ∀ x ∈ lazyRegs lz, x < sb.g.re ∧ (sa.g.re ≤ x ∨ Reg x))
    (hncond : ∀ x ∈ lazyRegs lz, HoonMap.get sb.g.cond x = none)
    (htag : ∀ q ∈ entries (A 0) lz, ∀ t, HoonMap.get sb.g.tags q.o = some t →
      region <:+ t ∨ ∃ x, Ent x ∧ HoonMap.get sa.g.tags x = some t)
    (hO : ∀ d, O d → d < sb.g.re) (hRr : ∀ x d, Rr x d → d < sb.g.re) :
    r = sb.g.re ∧ StructP sa.g gc Ent Reg Sur tgt region (· = o) (fun x d => (x = o ∧ d = r) ∨ Rr x d)
      (fun d => O d ∨ d = r) := by
  obtain ⟨rfl, K, w⟩ := kern_stat hk hokb.nodrop (fun k e h => (hokb.cond k e h).1)
  refine ⟨rfl, ?_⟩
  obtain ⟨M, G⟩ := S.spine
  have hbl : ∀ x, HoonMap.get gc.blocks x =
      (HoonMap.get sb.g.blocks x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩ := w.blocks
  have hinv : ∀ x b', HoonMap.get gc.blocks x = some b' →
      ∃ b, HoonMap.get sb.g.blocks x = some b ∧ b' = ⟨b.par, K x ++ b.body, b.fin⟩ := by
    intro x b' hb
    rw [hbl] at hb
    cases e : HoonMap.get sb.g.blocks x with
    | none => rw [e] at hb; cases hb
    | some b => rw [e] at hb; exact ⟨b, rfl, (Option.some.inj hb).symm⟩
  have htags : gc.tags = sb.g.tags := w.tags
  have hbo : gc.bo = sb.g.bo := w.bo
  have hid : gc.id = sb.g.id := w.id
  have hre : sb.g.re + 1 ≤ gc.re := w.re_le
  have hcold : ∀ k, k < sb.g.re + 1 → HoonMap.get gc.cond k = HoonMap.get sb.g.cond k := w.cond_old
  have hLo : ∀ q ∈ about (A 0) o lz, sa.g.bo ≤ q.o ∨ Ent q.o := by
    intro q hq
    rw [about_eq] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Or.inl ho
    · exact hent q hq
  have hLreg : ∀ q ∈ about (A 0) o lz, ∀ d ∈ flattenNeed q.sur.ned, d ∈ lazyRegs lz := fun q hq => about_regs hq
  have hMo : M o := (G.hd o rfl).resolve_right (fun ht => by have := htgt o ht; omega)
  have hrn : HoonMap.get sb.g.cond sb.g.re = none := cond_none_of_ge hokb (Nat.le_refl _)
  -- the step of `+kern` is local
  have hloc : Loc sb.g gc (fun x => ∃ q ∈ about (A 0) o lz, q.o = x) (fun _ => False)
      (fun t => ∃ x b, (∃ q ∈ about (A 0) o lz, q.o = x) ∧ HoonMap.get sb.g.blocks x = some b ∧
        t ∈ finTargets b.fin)
      (fun k => (∃ x b, (∃ q ∈ about (A 0) o lz, q.o = x) ∧ HoonMap.get sb.g.blocks x = some b ∧
        k ∈ blobRegs b) ∨ k ∈ lazyRegs lz) :=
    { bo_le := Nat.le_of_eq hbo.symm
      re_le := by omega
      id_le := Nat.le_of_eq hid.symm
      tags := fun x _ => by rw [htags]
      raw := fun x _ hE => by
        have hn : K x = [] := w.nil x (fun q hq e => hE ⟨q, hq, e⟩)
        rw [hbl, hn]
        cases HoonMap.get sb.g.blocks x <;> rfl
      edge := fun x b' hb hx t ht => by
        obtain ⟨b, hb0, rfl⟩ := hinv x b' hb
        have := (hokb.lab x b hb0).1
        rcases hx with hx | hx
        · omega
        · exact Or.inr ⟨x, b, hx, hb0, ht⟩
      names := fun x b' hb hx k hk => by
        obtain ⟨b, hb0, rfl⟩ := hinv x b' hb
        have := (hokb.lab x b hb0).1
        have hx' : ∃ q ∈ about (A 0) o lz, q.o = x := by
          rcases hx with hx | hx
          · omega
          · exact hx
        rcases (blobRegs_prep b (K x) k).1 hk with hk | ⟨p, hp, hk⟩
        · exact Or.inr (Or.inl ⟨x, b, hx', hb0, hk⟩)
        · rcases w.names x p hp k hk with h | ⟨q, hq, _, hkq⟩ | ⟨h1, _, _⟩
          · exact Or.inl (Nat.le_of_eq h.symm)
          · exact Or.inr (Or.inr (hLreg q hq k hkq))
          · exact Or.inl (Nat.le_of_succ_le h1)
      cond := fun k hk _ => hcold k (by omega) }
  refine ⟨?_, ?_, ?_, ?_, M, ?_⟩
  · refine S.loc.trans hloc (fun x ⟨q, hq, e⟩ => e ▸ hLo q hq) (fun k h => h.elim) ?_ ?_
    · rintro t ⟨x, b, ⟨q, hq, e⟩, hb, ht⟩
      exact S.loc.edge x b hb (e ▸ hLo q hq) t ht
    · rintro k (⟨x, b, ⟨q, hq, e⟩, hb, hk⟩ | hk)
      · exact S.loc.names x b hb (e ▸ hLo q hq) k hk
      · exact (hregs k hk).2.imp_right Or.inl
  · intro k e hk hn
    rcases w.pnew k e hk with h | ⟨_, _, he, _⟩
    · exact S.cdef k e h hn
    · exact Or.inl (by rw [he]; exact S.loc.re_le)
  · intro k e hk hn
    rcases w.pnew k e hk with h | ⟨_, _, _, q, hq, ht⟩
    · exact S.ctag k e h hn
    · have ht' : HoonMap.get sb.g.tags q.o = some e.2 := ht
      rw [about_eq] at hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Or.inl (G.tags o e.2 hMo ht')
      · exact htag q hq e.2 ht'
  · intro x b' hb d hdb hd hr
    obtain ⟨b, hb0, rfl⟩ := hinv x b' hb
    rcases (blockDefs_prep b (K x) d).1 hdb with hdb | hdb
    · exact S.dfr x b hb0 d hdb hd hr
    · have := S.loc.re_le
      rcases w.dst x d hdb with ⟨h1, _, _⟩ | ⟨q, hq, _, hdq⟩
      · have h1' : sb.g.re + 1 ≤ d := h1
        omega
      · rcases (hregs d (hLreg q hq d hdq)).2 with h | h
        · omega
        · exact (hr h).elim
  · exact
      { new := fun x hx => by rw [hbo]; exact G.new x hx
        ex := fun x hx => by
          have := G.ex x hx
          rw [hbl]
          cases e : HoonMap.get sb.g.blocks x with
          | none => rw [e] at this; cases this
          | some b => rfl
        hd := G.hd
        into := fun x b' hx hb t ht => by
          obtain ⟨b, hb0, rfl⟩ := hinv x b' hb
          exact G.into x b hx hb0 t ht
        closed := fun x b' hx hb t ht => by
          obtain ⟨b, hb0, rfl⟩ := hinv x b' hb
          exact G.closed x b hx hb0 t ht
        side := fun x b' hx hxx hb t ht => by
          obtain ⟨b, hb0, rfl⟩ := hinv x b' hb
          exact G.side x b hx hxx hb0 t ht
        prox := fun x b' hx hb k hk e he => by
          obtain ⟨b, hb0, rfl⟩ := hinv x b' hb
          rcases (blobRegs_prep b (K x) k).1 hk with hk | ⟨p, hp, hk⟩
          · have hkb : k < sb.g.re := blobRegs_lt hokb hb0 k hk
            rw [hcold k (by omega)] at he
            exact G.prox x b hx hb0 k hk e he
          · rcases w.names x p hp k hk with h | ⟨q, hq, _, hkq⟩ | ⟨h1, _, h3⟩
            · rw [hcold k (by omega), h, hrn] at he; cases he
            · have hkr := hLreg q hq k hkq
              rw [hcold k (by have := (hregs k hkr).1; omega), hncond k hkr] at he; cases he
            · have h1' : sb.g.re + 1 ≤ k := h1
              refine ⟨cond_none_of_ge hoka (by have := S.loc.re_le; omega), G.tags x e.2 hx (h3 e he)⟩
        tags := fun x t hx ht => by rw [htags] at ht; exact G.tags x t hx ht
        dfm := fun d hd h hh => by
          rcases hd with hd | hd
          · refine DefTo.prep hbl (fun y hr => ?_) (G.dfm d hd h hh)
            rcases hr with ⟨q, hq, e, hdq⟩ | hr
            · exact Or.inr (e ▸ w.cov q hq d hdq)
            · exact Or.inl (Or.inr hr)
          · have hho : h = o := hh
            have := G.ex o hMo
            cases e : HoonMap.get sb.g.blocks o with
            | none => rw [e] at this; cases this
            | some b =>
              rw [hho]
              exact DefTo.here (b := ⟨b.par, K o ++ b.body, b.fin⟩) (by rw [hbl, e]; rfl) (Or.inr (Or.inl ⟨rfl, hd⟩))
        n2 := fun d hd x b' hb hdb => by
          obtain ⟨b, hb0, rfl⟩ := hinv x b' hb
          rcases (blockDefs_prep b (K x) d).1 hdb with hdb | hdb
          · rcases hd with hd | hd
            · exact G.n2 d hd x b hb0 hdb
            · have := hokb.defs x b hb0 d (List.mem_append_right _ hdb)
              omega
          · rcases w.dst x d hdb with ⟨h1, _, _⟩ | ⟨q, hq, e, hdq⟩
            · have h1' : sb.g.re + 1 ≤ d := h1
              rcases hd with hd | hd
              · have := hO d hd; omega
              · omega
            · rcases hd with hd | hd
              · rcases G.oreq d hd x (Or.inl ⟨q, hq, e, hdq⟩) with h | h
                · exact h
                · have hxo : x = o := h
                  rw [hxo]; exact hMo
              · have := (hregs d (hLreg q hq d hdq)).1
                omega
        oreq := fun d hd x hr => by
          rcases hr with ⟨hxo, _⟩ | hr
          · exact Or.inr hxo
          · rcases hd with hd | hd
            · exact G.oreq d hd x (Or.inr hr)
            · have := hRr x d hr; omega }

/-- **The static part of a well formed state is kept by `+kern`**, when no register of the need is a proxy. -/
theorem StatOK.kern {sb : GenSf TM} {gc : Gen TM} {o r : Nat} {lz : Lazy LS} (hokb : StOK sb)
    (hst : StatOK sb.g) (hk : kern o lz sb.g = some (r, gc))
    (hncond : ∀ x ∈ lazyRegs lz, HoonMap.get sb.g.cond x = none) (hregs : ∀ x ∈ lazyRegs lz, x < sb.g.re) :
    StatOK gc := by
  obtain ⟨rfl, K, w⟩ := kern_stat hk hokb.nodrop (fun k e h => (hokb.cond k e h).1)
  have hbl : ∀ x, HoonMap.get gc.blocks x =
      (HoonMap.get sb.g.blocks x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩ := w.blocks
  have htags : gc.tags = sb.g.tags := w.tags
  have hbo : gc.bo = sb.g.bo := w.bo
  have hid : gc.id = sb.g.id := w.id
  have hcold : ∀ k, k < sb.g.re + 1 → HoonMap.get gc.cond k = HoonMap.get sb.g.cond k := w.cond_old
  have hrn : HoonMap.get sb.g.cond sb.g.re = none := cond_none_of_ge hokb (Nat.le_refl _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x b' hb k hk
    rw [hbl] at hb
    cases e : HoonMap.get sb.g.blocks x with
    | none => rw [e] at hb; cases hb
    | some b =>
      rw [e] at hb
      have hb' : b' = ⟨b.par, K x ++ b.body, b.fin⟩ := (Option.some.inj hb).symm
      subst hb'
      rcases List.mem_append.1 hk with hk | hk
      · rcases (blockDefs_prep b (K x) k).1 hk with hk | hk
        · have := hokb.defs x b e k (by
            rcases List.mem_append.1 hk with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ (List.mem_append_right _ h))
          rw [hcold k (by omega)]
          exact hst.prox x b e k (List.mem_append_left _ hk)
        · rcases w.dst x k hk with ⟨_, _, h3⟩ | ⟨q, hq, _, hkq⟩
          · exact h3
          · have hkr := about_regs hq k hkq
            rw [hcold k (by have := hregs k hkr; omega)]
            exact hncond k hkr
      · have hk' : k ∈ (Opt.getJmps b.fin).flatMap Opt.jmpRegs := hk
        have : k < sb.g.re := by
          obtain ⟨j, hj, hkj⟩ := List.mem_flatMap.1 hk'
          exact hokb.uses x b e k (List.mem_append_right _ (jmpRegs_finRegs hj k hkj))
        rw [hcold k (by omega)]
        exact hst.prox x b e k (List.mem_append_right _ hk')
  · intro k e hk
    rcases w.pnew k e hk with h | ⟨_, _, he, _⟩
    · have := (hokb.cond k e h).2
      rw [hcold e.1 (by omega)]
      exact hst.prox2 k e h
    · rw [he, hcold _ (Nat.lt_succ_self _)]; exact hrn
  · intro x t ht
    rw [htags] at ht
    rw [hbo]; exact hst.taglab x t ht
  · intro x t ht i hi
    rw [htags] at ht
    rw [hid]; exact hst.tagb x t ht i hi
  · intro k e hk i hi
    rw [hid]
    rcases w.pnew k e hk with h | ⟨_, _, _, q, _, hx⟩
    · exact hst.tagc k e h i hi
    · exact hst.tagb q.o e.2 hx i hi

end Formalization.SkaModel.RunSpec
