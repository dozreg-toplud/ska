import lemmas.Ska.CompRingContract

/-!
# The first blocker of `RingEraseU` / `RingEraseF`: a simulation up to rings (track K11)

`RingEraseU env nm` (`CompRingContract.lean`, the leaf `RingLeaves.eraseU`) asks that the mono
compile through rings and the one at `env.noRing` agree up to the erasure of the ring ops.
Everything the two compiles do is the same except the call ops of `callOpR` (`%caf` / `%csf`,
`%jmf` / `%jsf` where the plain run has `%cal` / `%csl`, `%jmp` / `%jsp`); the primitives that
read blocks back (`insertHop`, `lensHop`, `sectThread`, `addOps`, `CompLazyRun.lean`) look only at
`%hop` ends and prepend ops, which the erasure keeps.  So:

* `GenRing g g'`: two states of `+comp` equal up to the rings of their blocks.
* `CMSim m m0`: two steps that, from states equal up to rings, both crash or return the same value
  at states equal up to rings.
* **`RunSim R R0`** (ONE statement, the first blocker, to prove): every run of `R` simulates the
  run of `R0`.  `RingEraseU` needs `RunSim (runLCMR env true ~) (runLCM env.noRing true ~)`,
  `RingEraseF` needs `RunSim (runLCR env ~) (runLC env.noRing ~)` (and the same of the n-ary
  finish, `coerceLazyL`, `soft-done`).
* `CMSim.pure'`, `bind'`, `crash`, `ite'`, `re'`, `oo'`, `addOps'`, `needOrdAllocRegs_sim`: the
  combinators and the first ring-blind primitives (the start of the proof of `RunSim`).
* **`ringEraseU_of_sim`**: `RingEraseU` from `RunSim` of the mono runs, `+kerf` simulating itself
  and `toStraightF` relating blocks equal up to rings by `RingRel` (the two ring-blind steps
  after the run).  **`ringEraseF_of_sim`**: `RingEraseF` from `RunSim` of the n-ary runs,
  `coerceLazyL` simulating itself and the same `toStraightF` fact.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- Two states of `+comp` equal up to the rings of their blocks. -/
def GenRing (g g' : Gen Map) : Prop :=
  g.re = g'.re ∧ g.bo = g'.bo ∧ g.id = g'.id ∧ g.drop = g'.drop ∧ g.tags = g'.tags ∧ g.cond = g'.cond ∧
    ∀ k, (HoonMap.get g.blocks k).map eraseB = (HoonMap.get g'.blocks k).map eraseB

theorem genRing_refl (g : Gen Map) : GenRing g g := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- Two results of steps of `+comp` related up to rings: both crash, or the same value at states
equal up to rings. -/
def ResRing {α : Type} : Option (α × Gen Map) → Option (α × Gen Map) → Prop
  | Option.none, Option.none => True
  | some (a, g1), some (a0, g1') => a = a0 ∧ GenRing g1 g1'
  | _, _ => False

/-- **Two steps of `+comp` simulate each other up to rings.** -/
def CMSim {α : Type} (m m0 : CM Map α) : Prop :=
  ∀ g g', GenRing g g' → ResRing (m g) (m0 g')

namespace CMSim

theorem pure' {α : Type} (a : α) : CMSim (Map := Map) (pure a) (pure a) := fun _ _ h => ⟨rfl, h⟩

theorem bind' {α β : Type} {m m0 : CM Map α} {f f0 : α → CM Map β} (hm : CMSim m m0)
    (hf : ∀ a, CMSim (f a) (f0 a)) : CMSim (m >>= f) (m0 >>= f0) := by
  intro g g' hg
  have h := hm g g' hg
  show ResRing ((m g).bind fun p => f p.1 p.2) ((m0 g').bind fun p => f0 p.1 p.2)
  generalize m g = r at h ⊢
  generalize m0 g' = r0 at h ⊢
  rcases r with _ | ⟨a, g1⟩ <;> rcases r0 with _ | ⟨a0, g1'⟩
  · trivial
  · exact h.elim
  · exact h.elim
  obtain ⟨rfl, h1⟩ := h
  exact hf a g1 g1' h1

theorem crash {α : Type} : CMSim (Map := Map) (fun _ => Option.none : CM Map α) (fun _ => Option.none) :=
  fun _ _ _ => trivial

theorem ite' {α : Type} (c : Prop) [Decidable c] {a a0 b b0 : CM Map α} (ha : CMSim a a0) (hb : CMSim b b0) :
    CMSim (if c then a else b) (if c then a0 else b0) := by
  split
  · exact ha
  · exact hb

theorem re' : CMSim (Map := Map) re re := fun g g' h => by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h1 ▸ ⟨rfl, h2, h3, h4, h5, h6, h7⟩⟩

theorem oo' : CMSim (Map := Map) oo oo := fun g g' h => by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h2, h2 ▸ ⟨h1, rfl, h3, h4, h5, h6, h7⟩⟩

/-- `+add-ops` with the same ops on blocks equal up to rings. -/
theorem addOps' (o : Nat) (ops : List Pole) : CMSim (Map := Map) (addOps o ops) (addOps o ops) := by
  intro g g' h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  show ResRing (if g.drop then _ else _) (if g'.drop then _ else _)
  rw [h4]
  split
  · exact ⟨rfl, h1, h2, h3, h4, h5, h6, h7⟩
  · have hk := h7 o
    generalize HoonMap.get g.blocks o = b1 at hk ⊢
    generalize HoonMap.get g'.blocks o = b0 at hk ⊢
    rcases b1 with _ | b1 <;> rcases b0 with _ | b0
    · trivial
    · cases hk
    · cases hk
    have e : eraseB b1 = eraseB b0 := Option.some.inj hk
    refine ⟨rfl, h1, h2, h3, rfl, h5, h6, fun k => ?_⟩
    simp only [HoonMap.get_put]
    split
    · simp only [Option.map_some, eraseB, List.map_append]
      simp only [eraseB, Blob.mk.injEq] at e
      rw [e.2.1, e.1, e.2.2]
    · exact h7 k

end CMSim

/-- `needOrdAllocRegs` simulates itself (it moves only the register counter). -/
theorem needOrdAllocRegs_sim : ∀ nb : NeedOrd, CMSim (Map := Map) (needOrdAllocRegs nb) (needOrdAllocRegs nb)
  | NeedOrd.none => CMSim.pure' _
  | NeedOrd.this => CMSim.bind' CMSim.re' fun _ => CMSim.pure' _
  | NeedOrd.pair p q => CMSim.bind' (needOrdAllocRegs_sim p) fun _ => CMSim.bind' (needOrdAllocRegs_sim q) fun _ =>
      CMSim.ite' _ CMSim.crash (CMSim.pure' _)
  | NeedOrd.both p q => CMSim.bind' CMSim.re' fun _ => CMSim.bind' (needOrdAllocRegs_sim p) fun _ =>
      CMSim.bind' (needOrdAllocRegs_sim q) fun _ => CMSim.ite' _ CMSim.crash (CMSim.pure' _)

/-- **The first blocker of `RingEraseU` / `RingEraseF`** (to prove): every run of `R` simulates
the run of `R0` up to rings (at `runLCMR env true ~` / `runLCM env.noRing true ~`, and at
`runLCR env ~` / `runLC env.noRing ~`). -/
def RunSim (R R0 : Nomm → CGoalL S → List Nat → CM Map (NextL S)) : Prop :=
  ∀ nm goal region, CMSim (R nm goal region) (R0 nm goal region)

/-- **`RingEraseU` from the simulation of the mono runs**, with the two ring-blind steps after
the run: `+kerf` simulates itself, and `toStraightF` gives `RingRel` straights of blocks equal up
to rings. -/
theorem ringEraseU_of_sim {env : CallEnv} (nm : Nomm)
    (hR : RunSim (S := S) (Map := Map) (runLCMR env true Option.none) (runLCM env.noRing true Option.none))
    (hK : ∀ nex : NextL S, CMSim (Map := Map) (kerf nex) (kerf nex))
    (hT : ∀ (cond : Map (Nat × List Nat)) (bl bl' : Map Blob) (ned : Need) (o : Nat),
      (∀ k, (HoonMap.get bl k).map eraseB = (HoonMap.get bl' k).map eraseB) →
      RingRel (toStraightF cond bl ned o) (toStraightF cond bl' ned o)) :
    RingEraseU (S := S) (Map := Map) env nm := by
  unfold RingEraseU finishLUCMR finishLUCM
  have h1 := hR nm CGoalL.done [] gen0 gen0 (genRing_refl _)
  generalize runLCMR env true Option.none nm (CGoalL.done : CGoalL S) [] (gen0 : Gen Map) = r1 at h1 ⊢
  generalize runLCM env.noRing true Option.none nm (CGoalL.done : CGoalL S) [] (gen0 : Gen Map) = r0 at h1 ⊢
  rcases r1 with _ | ⟨nex, g1⟩ <;> rcases r0 with _ | ⟨nex0, g0⟩
  · trivial
  · exact h1.elim
  · exact h1.elim
  obtain ⟨rfl, hg⟩ := h1
  simp only [Option.bind_some]
  have h2 := hK nex g1 g0 hg
  generalize kerf nex g1 = k1 at h2 ⊢
  generalize kerf nex g0 = k0 at h2 ⊢
  rcases k1 with _ | ⟨⟨o, sub⟩, g2⟩ <;> rcases k0 with _ | ⟨⟨o0, sub0⟩, g2'⟩
  · trivial
  · exact h2.elim
  · exact h2.elim
  obtain ⟨he, hg2⟩ := h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  simp only [Option.bind_some]
  rw [hg2.2.2.2.2.2.1]
  exact hT _ _ _ _ _ hg2.2.2.2.2.2.2

/-- **`RingEraseF` from the simulation of the n-ary runs**, with `coerceLazyL` simulating itself
and `toStraightF` as in `ringEraseU_of_sim` (`needOrdAllocRegs` and `addOps` simulate themselves:
`needOrdAllocRegs_sim`, `CMSim.addOps'`). -/
theorem ringEraseF_of_sim {env : CallEnv} (nm : Nomm) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun))
    (hR : RunSim (S := S) (Map := Map) (runLCR env Option.none) (runLC env.noRing Option.none))
    (hC : ∀ (ned : Need) (o : Nat) (l : Lazy S), CMSim (Map := Map) (coerceLazyL ned less o l) (coerceLazyL ned less o l))
    (hT : ∀ (cond : Map (Nat × List Nat)) (bl bl' : Map Blob) (ned : Need) (o : Nat),
      (∀ k, (HoonMap.get bl k).map eraseB = (HoonMap.get bl' k).map eraseB) →
      RingRel (toStraightF cond bl ned o) (toStraightF cond bl' ned o)) :
    RingEraseF (S := S) (Map := Map) env nm ord less bake := by
  unfold RingEraseF finishLFCR finishLFC
  have h1 := hR nm CGoalL.done [] gen0 gen0 (genRing_refl _)
  generalize runLCR env Option.none nm (CGoalL.done : CGoalL S) [] (gen0 : Gen Map) = r1 at h1 ⊢
  generalize runLC env.noRing Option.none nm (CGoalL.done : CGoalL S) [] (gen0 : Gen Map) = r0 at h1 ⊢
  rcases r1 with _ | ⟨nex, g1⟩ <;> rcases r0 with _ | ⟨nex0, g0⟩
  · trivial
  · exact h1.elim
  · exact h1.elim
  obtain ⟨rfl, hg⟩ := h1
  simp only [Option.bind_some]
  split
  · trivial
  have h2 := needOrdAllocRegs_sim ord g1 g0 hg
  generalize needOrdAllocRegs ord g1 = k1 at h2 ⊢
  generalize needOrdAllocRegs ord g0 = k0 at h2 ⊢
  rcases k1 with _ | ⟨nf, g2⟩ <;> rcases k0 with _ | ⟨nf0, g2'⟩
  · trivial
  · exact h2.elim
  · exact h2.elim
  obtain ⟨rfl, hg2⟩ := h2
  simp only [Option.bind_some]
  have h3 := hC nf nex.th.there nex.laz g2 g2' hg2
  generalize coerceLazyL nf less nex.th.there nex.laz g2 = k1 at h3 ⊢
  generalize coerceLazyL nf less nex.th.there nex.laz g2' = k0 at h3 ⊢
  rcases k1 with _ | ⟨u, g3⟩ <;> rcases k0 with _ | ⟨u0, g3'⟩
  · trivial
  · exact h3.elim
  · exact h3.elim
  have h4 := CMSim.addOps' (Map := Map) nex.th.there ((bake nf).2.map fun (r, v) => Pole.imm v r) g3 g3' h3.2
  simp only [Option.bind_some]
  generalize addOps nex.th.there ((bake nf).2.map fun (r, v) => Pole.imm v r) g3 = k1 at h4 ⊢
  generalize addOps nex.th.there ((bake nf).2.map fun (r, v) => Pole.imm v r) g3' = k0 at h4 ⊢
  rcases k1 with _ | ⟨u, g4⟩ <;> rcases k0 with _ | ⟨u0, g4'⟩
  · trivial
  · exact h4.elim
  · exact h4.elim
  simp only [Option.bind_some]
  rw [h4.2.2.2.2.2.2.1]
  exact hT _ _ _ _ _ h4.2.2.2.2.2.2.2

end Comp
end SkaModel
end Formalization
