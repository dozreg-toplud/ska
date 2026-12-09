import lemmas.Ska.RunTotalBody
import lemmas.Ska.ForkSpec

/-!
# Old reach does not grow: the reach statement of `+fork` (tracks W28d, M22)

W28c's `ReachK` (`UpP.reach`) says that every step KEEPS old reach.  `SoftEmitAsk` (a) asks the other
half: reach from an old label does not GROW into other old labels (no label of another soft entry is
reached from a head).  A single step does not have it: `+insert-hop a o1 o2` re-points the old block
`a` to `o1`, made earlier by the same `+fork`.  The whole `+fork` has it.  The tool is a simulation:

* `SimR N g g'`: a map `φ` from the labels of `g'` to those of `g`, the identity on the old labels
  off `N`, undefined exactly on `N` (the root's kids and join), such that every jump of `g'` from a
  simulated label is simulated by a path of `g` (`SimE`).  `SimE.lift`: every path of `g'` from a
  simulated label is simulated; **`SimR.old_reach`**: a path of `g'` between two old labels off `N` is
  one of `g`.
* **`sr_forkL`** (track M22, from `+fork`'s exact spec `forkLoop_specX`, `Ska/ForkSpec.lean`): every
  label past the root's three is owned by an entry and simulates the target of the hop of the entry's
  old block (`hopT`); each such block jumps to a label of the same owner past the root's, or along
  that hop (`PutX.jumps`), and each re-pointed entry hops to a label it owns.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- Every block is below the label counter, and so is every label a jump leads to (part of `BG`). -/
structure TB (g : Gen Map) : Prop where
  bl : ∀ u b, HoonMap.get g.blocks u = some b → u < g.bo
  tg : ∀ u b j, HoonMap.get g.blocks u = some b → j ∈ finJumps b.fin → j.there < g.bo

/-- Every jump of `g'` from a label `φ` simulates is simulated by a path of `g` (through blocks from
`L` on, when the jump's block is). -/
def SimE (φ : Nat → Option Nat) (g g' : Gen Map) : Prop :=
  ∀ L u u' b j, L ≤ u → u < g'.bo → HoonMap.get g'.blocks u = some b → j ∈ finJumps b.fin → φ u = some u' →
    ∃ v', φ j.there = some v' ∧ RSince g L u' v'

/-- **`φ` simulates `g'` in `g` off `N`**: the identity on the old labels off `N`, undefined on `N`,
defined on every other label of `g'`, into the old labels off `N`. -/
structure SimP (N : Nat → Prop) (φ : Nat → Option Nat) (g g' : Gen Map) : Prop where
  id : ∀ u, u < g.bo → ¬ N u → φ u = some u
  old : ∀ u v, u < g.bo → φ u = some v → v = u
  none : ∀ u, N u → φ u = Option.none
  dom : ∀ u, u < g'.bo → ¬ N u → ∃ v, φ u = some v
  img : ∀ u v, φ u = some v → v < g.bo ∧ ¬ N v
  edge : SimE φ g g'

/-- **`g'` is simulated in `g` off `N`** (track W28d). -/
def SimR (N : Nat → Prop) (g g' : Gen Map) : Prop := ∃ φ, SimP N φ g g'

/-- **Every path of `g'` from a simulated label is simulated.** -/
theorem SimE.lift {φ : Nat → Option Nat} {g g' : Gen Map} (h : SimE φ g g') {L x z : Nat}
    (p : RSince g' L x z) : ∀ {x'}, φ x = some x' → ∃ z', φ z = some z' ∧ RSince g L x' z' := by
  induction p with
  | refl => exact fun e => ⟨_, e, RSince.refl _⟩
  | step hL hx hb hj _ ih =>
    intro x' e
    obtain ⟨v', ev, rv⟩ := h _ _ _ _ _ hL hx hb hj e
    obtain ⟨z', ez, rz⟩ := ih ev
    exact ⟨z', ez, rv.trans rz⟩

/-- **Old reach does not grow**: a path of `g'` between two old labels off `N` is one of `g`. -/
theorem SimR.old_reach {N : Nat → Prop} {g g' : Gen Map} (h : SimR N g g') {L x z : Nat} (hx : x < g.bo)
    (hn : ¬ N x) (p : RSince g' L x z) (hz : z < g.bo) : RSince g L x z := by
  obtain ⟨φ, P⟩ := h
  obtain ⟨z', ez, r⟩ := P.edge.lift p (P.id x hx hn)
  rw [P.old z z' hz ez] at r
  exact r


/-- The target of the hop that ends the block at `a`, or `a` (track M22). -/
def hopT (bl : Map Blob) (a : Nat) : Nat :=
  match HoonMap.get bl a with
  | some ⟨_, _, Termin.hop j⟩ => j.there
  | _ => a

theorem hopT_eq {bl : Map Blob} {a : Nat} {c : Blob} {jt : Jmp} (e : HoonMap.get bl a = some c)
    (hf : c.fin = Termin.hop jt) : hopT bl a = jt.there := by
  obtain ⟨p, bd, fn⟩ := c
  simp only at hf
  subst hf
  unfold hopT
  rw [e]

theorem hopT_lt {g : Gen Map} (hT : TB g) {a : Nat} (ha : a < g.bo) : hopT g.blocks a < g.bo := by
  unfold hopT
  cases e : HoonMap.get g.blocks a with
  | none => exact ha
  | some c =>
    obtain ⟨p, bd, fn⟩ := c
    cases fn <;> first | exact ha | exact hT.tg a _ _ e (by simp [finJumps])

/-- **The whole `+fork` is simulated off the three labels it makes first** (tracks W28e, M22): its
kids `o0 = g.bo`, `o1 = g.bo + 1` (made by its two `+oo`, the state `g2`) and the join; every other
label it makes simulates the target of the hop of its owner's old block (the exact spec
`forkLoop_specX`), so old reach does not grow (`forkL_oldReach`). -/
theorem sr_forkL {laz : Lazy S} {rc t : Nat} {g g2 g' : Gen Map} {x : Lazy S × Lazy S}
    (h : (forkLoop rc laz t g.bo (g.bo + 1) : CM Map (Lazy S × Lazy S)) g2 = some (x, g'))
    (bl2 : g2.blocks = g.blocks) (bo2 : g2.bo = g.bo + 2) (hT : TB g) (hd : g2.drop = false)
    (he : ∀ e ∈ entries laz, e.1 < g.bo) (ht : t < g.bo) :
    TB g' ∧ g'.drop = false ∧ g.bo + 3 ≤ g'.bo ∧ SimR (fun u => g.bo ≤ u ∧ u < g.bo + 3) g g' := by
  classical
  obtain ⟨l0, l1⟩ := x
  have hl : ∀ u b, HoonMap.get g2.blocks u = some b → u < g.bo := fun u b e => hT.bl u b (bl2 ▸ e)
  have n2 : ∀ u, g.bo ≤ u → HoonMap.get g2.blocks u = none := fun u hu => by
    cases e : HoonMap.get g2.blocks u with
    | none => rfl
    | some b => exact absurd (hl u b e) (by omega)
  -- the exact spec of the loop, against `g2` with the `bo` of `g`
  obtain ⟨g0, b0, S0, r0⟩ : ∃ g0 : Gen Map, g0.bo = g.bo ∧ Same g0 g2 ∧ g0.re = g2.re :=
    ⟨{ g2 with bo := g.bo }, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨ρ1, h1a, h1b⟩ : ∃ ρ1 : Nat → Nat, (∀ u, u < g.bo → ρ1 u = u) ∧ ∀ u, g.bo ≤ u → ρ1 u = t :=
    ⟨fun u => if u < g.bo then u else t, fun u hu => if_pos hu, fun u hu => if_neg (by omega)⟩
  have X0 := FkX.init rc (fun a => ∃ e ∈ entries laz, e.1 = a) t (g0 := g0)
    (fun u b e => by rw [b0]; exact hl u b (by rw [S0.bl]; exact e)) fun u hu => h1a u (by omega)
  have X2 := (X0.same (g' := g2) (ρ' := ρ1) S0 (by omega) (by omega) fun _ _ => rfl).1
  obtain ⟨⟨⟨-, b3, -, d3⟩, -, -, -, -⟩, St⟩ := forkLoop_specX rc (fun a => ∃ e ∈ entries laz, e.1 = a) t g0
    laz t g.bo (g.bo + 1) g2 g' l0 l1 h
  obtain ⟨ρ, X, Y, -, -, N⟩ := St hd ρ1 (g.bo + 3) g2.blocks X2 (FkY.init X2.lab (by omega))
    (fun e he' => ⟨⟨e, he', rfl⟩, by rw [b0]; exact he e he'⟩) (Or.inl (by omega)) (by omega) (by omega)
    (by omega) (by omega) (by omega) (n2 _ (Nat.le_refl _)) (n2 _ (by omega))
    (by rw [h1b _ (Nat.le_refl _), h1a t ht]) (by rw [h1b _ (by omega), h1a t ht]) (Or.inr (by omega)) (by omega)
  -- every jump below the counter
  have TBo : ∀ u b j, HoonMap.get g'.blocks u = some b → j ∈ finJumps b.fin → j.there < g'.bo := by
    intro u b j e hj
    rcases Nat.lt_or_ge u g.bo with hu | hu
    · rcases Y.old u (by omega) with e' | ⟨b0', jt, v, -, -, e2, -, e4, -⟩
      · rw [e', bl2] at e; have := hT.tg u b j e hj; omega
      · rw [e2] at e; cases e; simp only [finJumps, List.mem_singleton] at hj; subst hj; exact e4
    · rcases Nat.lt_or_ge u (g.bo + 3) with hu' | hu'
      · have : u = g.bo ∨ u = g.bo + 1 ∨ u = g2.bo := by omega
        rcases this with rfl | rfl | rfl
        · rw [N.kid0] at e; cases e; simp only [finJumps, List.mem_singleton] at hj; subst hj
          show g2.bo < g'.bo; omega
        · rw [N.kid1] at e; cases e; simp only [finJumps, List.mem_singleton] at hj; subst hj
          show g2.bo < g'.bo; omega
        · rw [N.join] at e; cases e; simp only [finJumps, List.mem_singleton] at hj; subst hj
          show t < g'.bo; omega
      · rcases (Y.new u b hu' e).jumps hj with ⟨-, h2, -⟩ | ⟨c, ec, hc⟩
        · exact h2
        · rw [bl2] at ec; have := hT.tg _ c j ec (by rw [hc]; simp [finJumps]); omega
  -- the simulation: the identity below `g.bo`, none on the root's three, the owner's hop target past them
  obtain ⟨φ, hφ⟩ : ∃ φ : Nat → Option Nat, ∀ u, φ u = if u < g.bo then some u else
      if u < g.bo + 3 ∨ g'.bo ≤ u then Option.none else some (hopT g.blocks (ρ u)) := ⟨_, fun _ => rfl⟩
  refine ⟨⟨X.lab, TBo⟩, by rw [d3, hd], by omega, φ, ⟨fun u hu hn => by rw [hφ, if_pos hu], fun u v hu e => ?_,
    fun u hn => by rw [hφ, if_neg (by omega), if_pos (Or.inl hn.2)], fun u hu hn => ?_, fun u v e => ?_, ?_⟩⟩
  · rw [hφ, if_pos hu] at e; cases e; rfl
  · by_cases h1 : u < g.bo
    · exact ⟨u, by rw [hφ, if_pos h1]⟩
    · exact ⟨_, by rw [hφ, if_neg h1, if_neg (by omega)]⟩
  · rw [hφ] at e
    by_cases h1 : u < g.bo
    · rw [if_pos h1] at e; cases e; exact ⟨h1, by omega⟩
    · by_cases h2 : u < g.bo + 3 ∨ g'.bo ≤ u
      · rw [if_neg h1, if_pos h2] at e; cases e
      · rw [if_neg h1, if_neg h2] at e; cases e
        have := hopT_lt hT (a := ρ u) (by have := Y.own u (by omega) (by omega); omega)
        exact ⟨this, by omega⟩
  · intro L u u' b j hL hu e hj eu
    rw [hφ] at eu
    by_cases h1 : u < g.bo
    · rw [if_pos h1] at eu; cases eu
      rcases Y.old u (by omega) with e' | ⟨b0', jt, v, e0, e1, e2, e3, e4, e5⟩
      · rw [e', bl2] at e
        have ht' := hT.tg u b j e hj
        exact ⟨j.there, by rw [hφ, if_pos ht'], RSince.step hL h1 e hj (RSince.refl _)⟩
      · rw [e2] at e; cases e
        simp only [finJumps, List.mem_singleton] at hj; subst hj
        rw [bl2] at e0
        refine ⟨jt.there, ?_, RSince.step hL h1 e0 (by rw [e1]; simp [finJumps]) (RSince.refl _)⟩
        show φ v = _
        rw [hφ, if_neg (by omega), if_neg (by omega), e5, hopT_eq e0 e1]
    · by_cases h2 : u < g.bo + 3 ∨ g'.bo ≤ u
      · rw [if_neg h1, if_pos h2] at eu; cases eu
      · rw [if_neg h1, if_neg h2] at eu; cases eu
        rcases (Y.new u b (by omega) e).jumps hj with ⟨f1, f2, f3⟩ | ⟨c, ec, hc⟩
        · exact ⟨_, by rw [hφ, if_neg (by omega), if_neg (by omega), f3], RSince.refl _⟩
        · rw [bl2] at ec
          have ht' := hT.tg _ c j ec (by rw [hc]; simp [finJumps])
          exact ⟨j.there, by rw [hφ, if_pos ht'], by rw [hopT_eq ec hc]; exact RSince.refl _⟩

/-- **Old reach does not grow over `+fork`** (track W28e): a path of `+fork`'s end between two labels
made before it is a path of its start. -/
theorem forkL_oldReach {nex : NextL S} {rc : Nat} {g g' : Gen Map} {x : NextL S × NextL S}
    (h : (forkL nex rc : CM Map (NextL S × NextL S)) g = some (x, g')) (hT : TB g) (hd : g.drop = false)
    (he : ∀ e ∈ entries nex.laz, e.1 < g.bo) (ht : nex.th.there < g.bo) {L a z : Nat} (ha : a < g.bo)
    (hz : z < g.bo) (p : RSince g' L a z) : RSince g L a z := by
  unfold forkL at h
  obtain ⟨o0, g1, e1, h⟩ := bind_some h
  obtain ⟨rfl, ⟨-, bo1, -, d1⟩, S1⟩ := FkSp.oo_eq e1
  obtain ⟨o1, g2, e2, h⟩ := bind_some h
  obtain ⟨rfl, ⟨-, bo2, -, d2⟩, S2⟩ := FkSp.oo_eq e2
  split at h
  · cases h
  obtain ⟨⟨l0, l1⟩, g3, e3, h⟩ := bind_some h
  have eg : g' = g3 := by simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
  subst eg
  rw [bo1] at e3
  exact (sr_forkL e3 (S1.trans S2).bl (by omega) hT (by rw [d2, d1, hd]) he ht).2.2.2.old_reach ha (by omega) p hz

/-- A path from a made label of a state whose jumps are below the counter ends below it. -/
theorem RSince.lt {g : Gen Map} {L x y : Nat} (hT : TB g) (p : RSince g L x y) (hx : x < g.bo) : y < g.bo := by
  induction p with
  | refl => exact hx
  | step _ _ hb hj _ ih => exact ih (hT.tg _ _ _ hb hj)

theorem BG.tb {g : Gen Map} (h : BG g) : TB g :=
  ⟨fun u b e => (h.blk u b e).2.1, fun u b j e hj => ((h.blk u b e).2.2.2 j (finJumps_finTs hj)).2.1⟩

/-- **Hole-free reach does not grow over a simulated run** (track W28e) off fresh labels, when every
fresh label has a block at its end. -/
theorem oldF_of_simR {N : Nat → Prop} {g g' : Gen Map} (S : SimR N g g') (hN : ∀ u, N u → g.bo ≤ u)
    (hT : TB g') (hbo : g.bo ≤ g'.bo) (hb : ∀ o, HasB g o → HasB g' o)
    (hfr : ∀ o, g.bo ≤ o → o < g'.bo → HasB g' o) : OldF g g' := by
  intro L x hx hf
  have hxN : ¬ N x := fun h => by have := hN x h; omega
  refine ⟨fun y p hL => ⟨p.lt hT (by omega), ?_⟩, fun z hz p => S.old_reach hx hxN p hz⟩
  by_cases hy : y < g.bo
  · obtain ⟨φ, P⟩ := S
    obtain ⟨y', ey, r⟩ := P.edge.lift p (P.id x hx hxN)
    rw [P.old y y' hy ey] at r
    exact hb y (hf y r hL).2
  · exact hfr y (by omega) (p.lt hT (by omega))

#check @TB
#check @SimE
#check @SimP
#check @SimR
#check @SimE.lift
#check @SimR.old_reach
#check @hopT
#check @hopT_eq
#check @hopT_lt
#check @sr_forkL
#check @forkL_oldReach
#check @RSince.lt
#check @BG.tb
#check @oldF_of_simR

end Comp
end SkaModel
end Formalization
