import lemmas.Ska.RunTotalBody

/-!
# Old reach does not grow: the reach statement of `+fork` (track W28d)

W28c's `ReachK` (`UpP.reach`) says that every step KEEPS old reach.  `SoftEmitAsk` (a) asks the other
half: reach from an old label does not GROW into other old labels (no label of another soft entry is
reached from a head).  A single step does not have it: `+insert-hop a o1 o2` re-points the old block
`a` to `o1`, made earlier by the same `+fork`.  The whole `+fork` has it, and so does every step but
`+insert-hop`.  The tool is a simulation:

* `SimR N g g'`: a map `φ` from the labels of `g'` to those of `g`, the identity on the old labels
  off `N`, undefined exactly on `N` (labels no simulated block leads to: the kids and the join while
  `+fork` fills them), such that every jump of `g'` from a simulated label is simulated by a path of
  `g` (`SimE`).  `SimE.lift`: every path of `g'` from a simulated label is simulated;
  **`SimR.old_reach`**: a path of `g'` between two old labels off `N` is one of `g`.
* `SimR.trans`, `SimR.congr`, `SimR.grow`, `SimR.hcl` (no simulated block leads to `N`).
* `simR_frame`: a step that keeps every old block off `N` and makes only labels of `N`.
* **`simR_insert`**: `+insert-hop ob oi1 oi2` at the end of the run of a fork entry: the labels `C` of
  its chain (`oi1`, the kids, the join, `oi2`) all simulate `ob`'s old target.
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

/-- A block that leads to a label of `N` is at a label of `N`. -/
def Hcl (N : Nat → Prop) (g : Gen Map) : Prop :=
  ∀ u b j, HoonMap.get g.blocks u = some b → j ∈ finJumps b.fin → N j.there → N u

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

/-- No simulated block leads to `N`. -/
theorem SimR.hcl {N : Nat → Prop} {g g' : Gen Map} (h : SimR N g g') (hT : TB g') : Hcl N g' := by
  obtain ⟨φ, P⟩ := h
  intro u b j hb hj hN
  refine Classical.byContradiction fun hu => ?_
  obtain ⟨u', eu⟩ := P.dom u (hT.bl u b hb) hu
  obtain ⟨v', ev, -⟩ := P.edge 0 u u' b j (Nat.zero_le _) (hT.bl u b hb) hb hj eu
  rw [P.none _ hN] at ev
  cases ev

theorem SimR.trans {N : Nat → Prop} {a b c : Gen Map} (h1 : SimR N a b) (h2 : SimR N b c) (hab : a.bo ≤ b.bo) :
    SimR N a c := by
  obtain ⟨φ1, P1⟩ := h1
  obtain ⟨φ2, P2⟩ := h2
  refine ⟨fun u => (φ2 u).bind φ1, ⟨fun u hu hn => ?_, fun u v hu e => ?_, fun u hn => ?_, fun u hu hn => ?_,
    fun u v e => ?_, ?_⟩⟩
  · show (φ2 u).bind φ1 = _
    rw [P2.id u (Nat.lt_of_lt_of_le hu hab) hn]
    exact P1.id u hu hn
  · change (φ2 u).bind φ1 = _ at e
    cases e2 : φ2 u with
    | none => rw [e2] at e; cases e
    | some w =>
      rw [e2] at e
      have := P2.old u w (Nat.lt_of_lt_of_le hu hab) e2
      subst this
      exact P1.old _ v hu e
  · show (φ2 u).bind φ1 = _
    rw [P2.none u hn]
    rfl
  · obtain ⟨w, ew⟩ := P2.dom u hu hn
    obtain ⟨hw, hnw⟩ := P2.img u w ew
    obtain ⟨v, ev⟩ := P1.dom w hw hnw
    exact ⟨v, by show (φ2 u).bind φ1 = _; rw [ew]; exact ev⟩
  · change (φ2 u).bind φ1 = _ at e
    cases e2 : φ2 u with
    | none => rw [e2] at e; cases e
    | some w => rw [e2] at e; exact P1.img w v e
  · intro L u u' bb j hL hu hb hj e
    change (φ2 u).bind φ1 = _ at e
    cases e2 : φ2 u with
    | none => rw [e2] at e; cases e
    | some w =>
      rw [e2] at e
      obtain ⟨v1, ev1, r1⟩ := P2.edge L u w bb j hL hu hb hj e2
      obtain ⟨v', ev', r'⟩ := P1.edge.lift r1 e
      exact ⟨v', by show (φ2 j.there).bind φ1 = _; rw [ev1]; exact ev', r'⟩

/-- The set off which a simulation is taken, up to equivalence. -/
theorem SimR.congr {N N' : Nat → Prop} {g g' : Gen Map} (h : SimR N g g') (e : ∀ u, N u ↔ N' u) : SimR N' g g' := by
  obtain ⟨φ, P⟩ := h
  exact ⟨φ, fun u hu hn => P.id u hu fun h => hn ((e u).1 h), P.old, fun u hn => P.none u ((e u).2 hn),
    fun u hu hn => P.dom u hu fun h => hn ((e u).1 h),
    fun u v ev => ⟨(P.img u v ev).1, fun h => (P.img u v ev).2 ((e v).2 h)⟩, P.edge⟩

/-- **More labels off the simulation**, made after the end. -/
theorem SimR.grow {N D : Nat → Prop} {g g' : Gen Map} (h : SimR N g g') (hT : TB g') (hbo : g.bo ≤ g'.bo)
    (hD : ∀ u, D u → g'.bo ≤ u) : SimR (fun u => N u ∨ D u) g g' := by
  classical
  obtain ⟨φ, P⟩ := h
  have nD : ∀ u, u < g'.bo → ¬ D u := fun u hu hd => by have := hD u hd; omega
  refine ⟨fun u => if D u then Option.none else φ u, ⟨fun u hu hn => ?_, fun u v hu e => ?_, fun u hn => ?_,
    fun u hu hn => ?_, fun u v e => ?_, ?_⟩⟩
  · rw [if_neg (nD u (by omega))]; exact P.id u hu fun h => hn (Or.inl h)
  · rw [if_neg (nD u (by omega))] at e; exact P.old u v hu e
  · by_cases hd : D u
    · rw [if_pos hd]
    · rw [if_neg hd]; exact P.none u (hn.resolve_right hd)
  · rw [if_neg (nD u hu)]; exact P.dom u hu fun h => hn (Or.inl h)
  · by_cases hd : D u
    · rw [if_pos hd] at e; cases e
    · rw [if_neg hd] at e
      obtain ⟨h1, h2⟩ := P.img u v e
      exact ⟨h1, fun h => h.elim h2 (nD v (by omega))⟩
  · intro L u u' b j hL hu hb hj e
    dsimp only at e ⊢
    rw [if_neg (nD u hu)] at e
    obtain ⟨v', ev, r⟩ := P.edge L u u' b j hL hu hb hj e
    exact ⟨v', by rw [if_neg (nD _ (hT.tg u b j hb hj))]; exact ev, r⟩

/-- **A step that keeps every old block off `N` and makes only labels of `N`** is simulated off `N`
(when no block leads to `N`). -/
theorem simR_frame {N : Nat → Prop} {g g' : Gen Map} (hT : TB g) (hc : Hcl N g) (hbo : g.bo ≤ g'.bo)
    (hk : ∀ u, u < g.bo → ¬ N u → HoonMap.get g'.blocks u = HoonMap.get g.blocks u)
    (hf : ∀ u, g.bo ≤ u → u < g'.bo → N u) : SimR N g g' := by
  classical
  refine ⟨fun u => if u < g.bo ∧ ¬ N u then some u else Option.none, ⟨fun u hu hn => ?_, fun u v hu e => ?_,
    fun u hn => ?_, fun u hu hn => ?_, fun u v e => ?_, ?_⟩⟩
  · rw [if_pos ⟨hu, hn⟩]
  · split at e
    · cases e; rfl
    · cases e
  · rw [if_neg fun h => h.2 hn]
  · have : u < g.bo := Classical.byContradiction fun h => hn (hf u (by omega) hu)
    exact ⟨u, by rw [if_pos ⟨this, hn⟩]⟩
  · split at e
    · rename_i c; cases e; exact c
    · cases e
  · intro L u u' b j hL hu hb hj e
    dsimp only at e ⊢
    split at e
    · rename_i c
      cases e
      rw [hk u c.1 c.2] at hb
      have ht := hT.tg u b j hb hj
      have hn : ¬ N j.there := fun h => c.2 (hc u b j hb hj h)
      exact ⟨j.there, by rw [if_pos ⟨ht, hn⟩], RSince.step hL c.1 hb hj (RSince.refl _)⟩
    · cases e

/-- **`+insert-hop ob oi1 oi2` closes a chain** (track W28d): at the end of the run of a fork entry
`ob`, the labels `C` of its chain (`oi1`, the kids, the join, `oi2`: made since `g`, off the
simulation until now, leading only into `C` but `oi2`, which gets `ob`'s old end) all simulate
`ob`'s old target. -/
theorem simR_insert {N C : Nat → Prop} {g g5 g6 : Gen Map} {ob oi1 oi2 : Nat} {b : Blob} {jt : Jmp}
    (h : SimR (fun u => N u ∨ C u) g g5) (hC : ∀ u, C u → g.bo ≤ u) (hNC : ∀ u, N u → ¬ C u)
    (hob : ob < g.bo) (hobN : ¬ N ob) (h1 : C oi1) (h2 : C oi2) (hbo : g.bo ≤ g5.bo)
    (eb : HoonMap.get g5.blocks ob = some b) (fb : b.fin = Termin.hop jt)
    (hcc : ∀ u, C u → u ≠ oi2 → ∀ b' j, HoonMap.get g5.blocks u = some b' → j ∈ finJumps b'.fin → C j.there)
    (e6bo : g6.bo = g5.bo)
    (e6 : g6.blocks = HoonMap.put (HoonMap.put g5.blocks oi2 ⟨[], b.body, b.fin⟩) ob
      { b with body := [], fin := Termin.hop ⟨[], oi1⟩ }) :
    SimR N g g6 := by
  classical
  obtain ⟨φ, P⟩ := h
  have hobC : ¬ C ob := fun hc => by have := hC ob hc; omega
  have eob : φ ob = some ob := P.id ob hob fun h => h.elim hobN hobC
  have T : ∀ L, L ≤ ob → ∃ v, φ jt.there = some v ∧ RSince g L ob v := fun L hL =>
    P.edge L ob ob b jt hL (by omega) eb (by rw [fb]; simp [finJumps]) eob
  obtain ⟨v0, ev0, -⟩ := T 0 (Nat.zero_le _)
  have nC : ∀ u, u < g.bo → ¬ C u := fun u hu hc => by have := hC u hc; omega
  refine ⟨fun u => if C u then φ jt.there else φ u, ⟨fun u hu hn => ?_, fun u v hu e => ?_, fun u hn => ?_,
    fun u hu hn => ?_, fun u v e => ?_, ?_⟩⟩
  · rw [if_neg (nC u hu)]; exact P.id u hu fun h => h.elim hn (nC u hu)
  · rw [if_neg (nC u hu)] at e; exact P.old u v hu e
  · rw [if_neg (hNC u hn)]; exact P.none u (Or.inl hn)
  · by_cases hc : C u
    · rw [if_pos hc]; exact ⟨v0, ev0⟩
    · rw [if_neg hc]; exact P.dom u (by omega) fun h => h.elim hn hc
  · have k : ∀ w, φ w = some v → v < g.bo ∧ ¬ N v := fun w ew =>
      ⟨(P.img w v ew).1, fun hn => (P.img w v ew).2 (Or.inl hn)⟩
    split at e
    · exact k _ e
    · exact k _ e
  · intro L u u' b' j hL hu hb hj e
    dsimp only at e ⊢
    rw [e6] at hb
    simp only [HoonMap.get_put] at hb
    by_cases hu1 : u = ob
    · rw [if_pos hu1] at hb
      cases hb
      simp only [finJumps, List.mem_singleton] at hj
      have hcu : ¬ C u := by rw [hu1]; exact hobC
      rw [if_neg hcu, hu1, eob] at e
      cases e
      obtain ⟨v, ev, rv⟩ := T L (by omega)
      exact ⟨v, by rw [hj, if_pos h1]; exact ev, rv⟩
    · rw [if_neg hu1] at hb
      by_cases hu2 : u = oi2
      · rw [if_pos hu2] at hb
        cases hb
        rw [fb] at hj
        simp only [finJumps, List.mem_singleton] at hj
        have hcu : C u := by rw [hu2]; exact h2
        rw [if_pos hcu] at e
        refine ⟨u', ?_, RSince.refl _⟩
        rw [hj]
        split
        · exact e
        · exact e
      · rw [if_neg hu2] at hb
        by_cases hc : C u
        · rw [if_pos hc] at e
          exact ⟨u', by rw [if_pos (hcc u hc hu2 b' j hb hj)]; exact e, RSince.refl _⟩
        · rw [if_neg hc] at e
          obtain ⟨v', ev', rv'⟩ := P.edge L u u' b' j hL (by omega) hb hj e
          have : ¬ C j.there := fun hc' => by rw [P.none _ (Or.inr hc')] at ev'; cases ev'
          exact ⟨v', by rw [if_neg this]; exact ev', rv'⟩

/-! ## The primitives of `+fork`, as runs -/

theorem TB.mono {g g' : Gen Map} (h : TB g) (hb : g'.blocks = g.blocks) (hbo : g.bo ≤ g'.bo) : TB g' :=
  ⟨fun u b e => Nat.lt_of_lt_of_le (h.bl u b (hb ▸ e)) hbo, fun u b j e hj => Nat.lt_of_lt_of_le (h.tg u b j (hb ▸ e) hj) hbo⟩

/-- A block written at a label below a counter `k`, its jumps below `k`. -/
theorem TB.put {g : Gen Map} {k o : Nat} {b : Blob} (h : TB g) (hk : g.bo ≤ k) (ho : o < k)
    (hb : ∀ j ∈ finJumps b.fin, j.there < k) : TB { g with bo := k, blocks := HoonMap.put g.blocks o b } :=
  ⟨fun u b' e => by
    simp only [HoonMap.get_put] at e
    split at e
    · rename_i hu; rw [hu]; exact ho
    · exact Nat.lt_of_lt_of_le (h.bl u b' e) hk,
   fun u b' j e hj => by
    simp only [HoonMap.get_put] at e
    split at e
    · cases e; exact hb j hj
    · exact Nat.lt_of_lt_of_le (h.tg u b' j e hj) hk⟩

/-- Block `u` ends in jumps to `t` only. -/
def JTo (g : Gen Map) (u t : Nat) : Prop := ∃ b, HoonMap.get g.blocks u = some b ∧ ∀ j ∈ finJumps b.fin, j.there = t

theorem JTo.keep {g g' : Gen Map} {u t : Nat} (h : JTo g u t) (e : HoonMap.get g'.blocks u = HoonMap.get g.blocks u) :
    JTo g' u t := by
  obtain ⟨b, eb, hb⟩ := h; exact ⟨b, by rw [e]; exact eb, hb⟩

theorem oo_eq {g g' : Gen Map} {a : Nat} (h : (oo : CM Map Nat) g = some (a, g')) :
    a = g.bo ∧ g' = { g with bo := g.bo + 1 } := by
  cases h; exact ⟨rfl, rfl⟩

theorem copyTag_same {g g' : Gen Map} {frm : Nat} {tos : List Nat} {x : Unit}
    (h : (copyTag frm tos : CM Map Unit) g = some (x, g')) : g'.blocks = g.blocks ∧ g'.bo = g.bo ∧ g'.drop = g.drop := by
  unfold copyTag at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases e : HoonMap.get g.tags frm with
    | none => rw [e] at h; cases h
    | some r => rw [e] at h; cases h; exact ⟨rfl, rfl, rfl⟩

theorem proxy_drop {g g' : Gen Map} {r o p : Nat} (e : (proxy r o : CM Map Nat) g = some (p, g')) : g'.drop = g.drop := by
  unfold proxy at e
  dsimp only at e
  split at e
  · cases e; rfl
  · cases ht : HoonMap.get g.tags o with
    | none => rw [ht] at e; cases e
    | some t => rw [ht] at e; cases e; rfl

theorem emir_eq {g g' : Gen Map} {o : Nat} {b : Blob} {x : Unit} (hd : g.drop = false)
    (h : (emir o b : CM Map Unit) g = some (x, g')) : g' = { g with blocks := HoonMap.put g.blocks o b } := by
  have e : (emir o b : CM Map Unit) g = some ((), { g with blocks := HoonMap.put g.blocks o b }) := by
    simp [emir, hd]
  rw [e] at h
  cases h; rfl

theorem emit_eq {g g' : Gen Map} {b : Blob} {o : Nat} (hd : g.drop = false) (h : (emit b : CM Map Nat) g = some (o, g')) :
    o = g.bo ∧ g' = { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b } := by
  rw [emit_apply] at h
  cases h
  exact ⟨rfl, by simp [Gen.emitted, hd]⟩

theorem insertHop_eq {g g' : Gen Map} {a o1 o2 : Nat} {x : Unit} (hd : g.drop = false)
    (h : (insertHop a o1 o2 : CM Map Unit) g = some (x, g')) :
    ∃ b jt, HoonMap.get g.blocks a = some b ∧ b.fin = Termin.hop jt ∧
      g' = { g with blocks := (HoonMap.put (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) a
        { b with body := [], fin := Termin.hop ⟨[], o1⟩ }) } := by
  unfold insertHop at h
  rw [if_neg (by simp [hd])] at h
  obtain ⟨b, eb, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i jt hf
    split at h
    · cases h
    · cases h; exact ⟨b, jt, eb, hf, rfl⟩
  · cases h

theorem forkNeedGo_same : ∀ (ned : Need) {g g' : Gen Map} {x : Need × Need},
    (forkNeedGo ned : CM Map (Need × Need)) g = some (x, g') → g'.blocks = g.blocks ∧ g'.bo = g.bo ∧ g'.drop = g.drop
  | Need.none, g, g', x, h => by cases h; exact ⟨rfl, rfl, rfl⟩
  | Need.this _, g, g', x, h => by
    unfold forkNeedGo at h
    obtain ⟨r0, g1, e1, h⟩ := bind_some h
    obtain ⟨r1, g2, e2, h⟩ := bind_some h
    cases e1; cases e2; cases h; exact ⟨rfl, rfl, rfl⟩
  | Need.pair p q, g, g', x, h => by
    unfold forkNeedGo at h
    obtain ⟨⟨h0, h1⟩, g1, e1, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨⟨t0, t1⟩, g2, e2, h⟩ := bind_some h
    cases h
    obtain ⟨a1, b1, c1⟩ := forkNeedGo_same p e1
    obtain ⟨a2, b2, c2⟩ := forkNeedGo_same q e2
    exact ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩
  | Need.both _ hd tl, g, g', x, h => by
    unfold forkNeedGo at h
    obtain ⟨r0, g1, e1, h⟩ := bind_some h
    obtain ⟨r1, g2, e2, h⟩ := bind_some h
    cases e1; cases e2
    obtain ⟨⟨h0, h1⟩, g3, e3, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨⟨t0, t1⟩, g4, e4, h⟩ := bind_some h
    cases h
    obtain ⟨a1, b1, c1⟩ := forkNeedGo_same hd e3
    obtain ⟨a2, b2, c2⟩ := forkNeedGo_same tl e4
    exact ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩

/-- **`+fork-need` is simulated off `N` and its join** (the kids `o0`, `o1` in `N`): it writes the
kids and makes the join `g.bo`, which hops to `o`. -/
theorem sr_forkNeed {N : Nat → Prop} {ned : Need} {o o0 o1 : Nat} {g g' : Gen Map} {x : Need × Need}
    (h : (forkNeed ned o o0 o1 : CM Map (Need × Need)) g = some (x, g')) (hT : TB g) (hd : g.drop = false)
    (hc : Hcl N g) (h0 : N o0) (h1 : N o1) (l0 : o0 < g.bo) (l1 : o1 < g.bo) (lo : o < g.bo) :
    TB g' ∧ g'.drop = false ∧ g'.bo = g.bo + 1 ∧ SimR (fun u => N u ∨ u = g.bo) g g' ∧
      (∀ u, u < g.bo → u ≠ o0 → u ≠ o1 → HoonMap.get g'.blocks u = HoonMap.get g.blocks u) ∧
      JTo g' o0 g.bo ∧ JTo g' o1 g.bo ∧ JTo g' g.bo o := by
  unfold forkNeed at h
  obtain ⟨⟨n0, n1⟩, ga, ea, h⟩ := bind_some h
  obtain ⟨bla, boa, da⟩ := forkNeedGo_same ned ea
  dsimp only at h
  obtain ⟨barg, gb, eb, h⟩ := bind_some h
  obtain ⟨hbarg, rfl⟩ := emit_eq (da.trans hd) eb
  obtain ⟨u1, gc, ec, h⟩ := bind_some h
  obtain rfl := emir_eq (by simp [da, hd]) ec
  obtain ⟨u2, gd, ed, h⟩ := bind_some h
  obtain rfl := emir_eq (by simp [da, hd]) ed
  cases h
  subst hbarg
  have get' : ∀ u, HoonMap.get (HoonMap.put (HoonMap.put (HoonMap.put ga.blocks ga.bo
      ⟨flattenNeed ned, [], Termin.hop (jmp0 o)⟩) o0 ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, ga.bo⟩⟩) o1
      ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, ga.bo⟩⟩) u =
      if u = o1 then some ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, ga.bo⟩⟩ else
      if u = o0 then some ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, ga.bo⟩⟩ else
      if u = ga.bo then some ⟨flattenNeed ned, [], Termin.hop (jmp0 o)⟩ else HoonMap.get g.blocks u := by
    intro u; simp only [HoonMap.get_put, bla]
  have fr : ∀ u, u < g.bo → u ≠ o0 → u ≠ o1 → HoonMap.get (HoonMap.put (HoonMap.put (HoonMap.put ga.blocks ga.bo
      ⟨flattenNeed ned, [], Termin.hop (jmp0 o)⟩) o0 ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, ga.bo⟩⟩) o1
      ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, ga.bo⟩⟩) u = HoonMap.get g.blocks u := fun u hu h0' h1' => by
    rw [get', if_neg h1', if_neg h0', if_neg (by omega)]
  refine ⟨⟨fun u b e => ?_, fun u b j e hj => ?_⟩, by simp [da, hd], by simp [boa], ?_, fr, ?_, ?_, ?_⟩
  · simp only at e ⊢
    rw [get'] at e
    split at e
    · omega
    · split at e
      · omega
      · split at e
        · omega
        · have := hT.bl u b e; omega
  · simp only at e ⊢
    rw [get'] at e
    split at e
    · cases e; simp [finJumps] at hj; subst hj; simp
    · split at e
      · cases e; simp [finJumps] at hj; subst hj; simp
      · split at e
        · cases e; simp [finJumps, jmp0] at hj; subst hj; simp; omega
        · have := hT.tg u b j e hj; omega
  · refine simR_frame hT (fun u b j hb hj hN => hN.elim (fun hN => Or.inl (hc u b j hb hj hN)) fun he => ?_)
      (by simp [boa]) (fun u hu hn => ?_) (fun u hu hu' => ?_)
    · have := hT.tg u b j hb hj; omega
    · exact fr u hu (fun e => hn (Or.inl (e ▸ h0))) (fun e => hn (Or.inl (e ▸ h1)))
    · simp only at hu'; exact Or.inr (by omega)
  · rw [← boa]
    by_cases e : o0 = o1
    · exact ⟨_, by simp only; rw [get', if_pos e], fun j hj => by simp [finJumps] at hj; subst hj; rfl⟩
    · exact ⟨_, by simp only; rw [get', if_neg e, if_pos rfl], fun j hj => by simp [finJumps] at hj; subst hj; rfl⟩
  · rw [← boa]; exact ⟨_, by simp only; rw [get', if_pos rfl], fun j hj => by simp [finJumps] at hj; subst hj; rfl⟩
  · rw [← boa]
    have n1 : ga.bo ≠ o1 := by omega
    have n0 : ga.bo ≠ o0 := by omega
    exact ⟨_, by simp only; rw [get', if_neg n1, if_neg n0, if_pos rfl],
      fun j hj => by simp [finJumps, jmp0] at hj; subst hj; rfl⟩

/-! ## `+fork`'s loop is simulated (track W28e) -/

theorem oo_facts {g g' : Gen Map} {a : Nat} (h : (oo : CM Map Nat) g = some (a, g')) :
    a = g.bo ∧ g'.bo = g.bo + 1 ∧ g'.blocks = g.blocks ∧ g'.drop = g.drop := by
  obtain ⟨rfl, rfl⟩ := oo_eq h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem simR_refl {N : Nat → Prop} {g : Gen Map} (hT : TB g) (hc : Hcl N g) : SimR N g g :=
  simR_frame hT hc (Nat.le_refl _) (fun _ _ _ => rfl) fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)

/-- No block of `g` leads to a label made after it. -/
theorem Hcl.fresh {N D : Nat → Prop} {g g' : Gen Map} (hc : Hcl N g) (hT : TB g) (hb : g'.blocks = g.blocks)
    (hD : ∀ u, D u → g.bo ≤ u) : Hcl (fun u => N u ∨ D u) g' := by
  intro u b j e hj h
  rw [hb] at e
  rcases h with h | h
  · exact Or.inl (hc u b j e hj h)
  · have := hT.tg u b j e hj; have := hD _ h; omega

/-- **A wider set off the simulation**, whose new labels are made after the end. -/
theorem SimR.widen {N M : Nat → Prop} {g g' : Gen Map} (h : SimR N g g') (hT : TB g') (hbo : g.bo ≤ g'.bo)
    (hNM : ∀ u, N u → M u) (hMN : ∀ u, M u → N u ∨ g'.bo ≤ u) : SimR M g g' :=
  (h.grow hT hbo (D := fun u => M u ∧ g'.bo ≤ u) fun _ h => h.2).congr fun u =>
    ⟨fun h => h.elim (hNM u) And.left, fun h => (hMN u h).elim Or.inl fun h' => Or.inr ⟨h, h'⟩⟩

theorem JTo.there {g : Gen Map} {u t : Nat} {b : Blob} {j : Jmp} (h : JTo g u t)
    (e : HoonMap.get g.blocks u = some b) (hj : j ∈ finJumps b.fin) : j.there = t := by
  obtain ⟨b', e', hb⟩ := h; rw [e] at e'; cases e'; exact hb j hj

/-- `+insert-hop a o1 o2` keeps `TB` when `o1`, `o2` are below the counter. -/
theorem TB.ins {g g' : Gen Map} {a o1 o2 : Nat} {b : Blob} (h : TB g) (eb : HoonMap.get g.blocks a = some b)
    (h1 : o1 < g.bo) (h2 : o2 < g.bo) (hbo : g'.bo = g.bo)
    (e : g'.blocks = HoonMap.put (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) a
      { b with body := [], fin := Termin.hop ⟨[], o1⟩ }) : TB g' := by
  have ha := h.bl a b eb
  refine ⟨fun u b' e' => ?_, fun u b' j e' hj => ?_⟩ <;> rw [e] at e' <;> simp only [HoonMap.get_put] at e' <;> rw [hbo]
  · split at e'
    · omega
    · split at e'
      · omega
      · exact h.bl u b' e'
  · split at e'
    · cases e'; simp only [finJumps, List.mem_singleton] at hj; subst hj; exact h1
    · split at e'
      · cases e'; exact h.tg a b j eb hj
      · exact h.tg u b' j e' hj

/-- The brz block `+fork` emits between two kids keeps `TB`. -/
theorem TB.brz {g : Gen Map} {p a0 a1 : Nat} (h : TB g) (h0 : a0 < g.bo) (h1 : a1 < g.bo) :
    TB { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo ⟨[], [], Termin.brz p (jmp0 a0) (jmp0 a1)⟩ } :=
  h.put (by simp) (by simp) fun j hj => by
    simp only [finJumps, jmp0, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> simp <;> omega

mutual
/-- **`+fork`'s loop is simulated** (track W28e): from a state where no block leads to `N` (the labels
being filled, from `F` on; every entry of the tree below `F`), the loop at kids `o0`, `o1` of `N` is
simulated off `N` and its join `g.bo`; it keeps every block from `F` on but the kids, the kids hop to
the join and the join to `o`. -/
theorem sr_forkLoop (rc F : Nat) : ∀ (l : Lazy S) (N : Nat → Prop) (o o0 o1 : Nat) (g g' : Gen Map)
    (x : Lazy S × Lazy S), (forkLoop rc l o o0 o1 : CM Map (Lazy S × Lazy S)) g = some (x, g') →
    TB g → g.drop = false → Hcl N g → (∀ u, N u → F ≤ u ∧ u < g.bo) → F ≤ g.bo → (∀ e ∈ entries l, e.1 < F) →
    N o0 → N o1 → o < g.bo →
    TB g' ∧ g'.drop = false ∧ g.bo < g'.bo ∧ SimR (fun u => N u ∨ u = g.bo) g g' ∧
      (∀ u, F ≤ u → u < g.bo → u ≠ o0 → u ≠ o1 → HoonMap.get g'.blocks u = HoonMap.get g.blocks u) ∧
      JTo g' o0 g.bo ∧ JTo g' o1 g.bo ∧ JTo g' g.bo o
  | Lazy.mk sur fk bd, N, o, o0, o1, g, g', x, h, hT, hd, hc, hN, hF, he, h0, h1, lo => by
    rw [forkLoop] at h
    obtain ⟨hf, hb⟩ := fb_entries_mk (E := (· < F)) he
    obtain ⟨⟨s0, s1⟩, ga, ea, h⟩ := bind_some h
    unfold forkSure at ea
    obtain ⟨⟨n0, n1⟩, gb, eb, ea⟩ := bind_some ea
    have ega : ga = gb := by simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at ea; exact ea.2.symm
    rw [ega] at h
    obtain ⟨T1, d1, b1, S1, F1, J0, J1, Jo⟩ := sr_forkNeed eb hT hd hc h0 h1 (hN o0 h0).2 (hN o1 h1).2 lo
    try dsimp only at h
    obtain ⟨⟨f0, f1⟩, gc, ec, h⟩ := bind_some h
    have hN1 : ∀ u, (N u ∨ u = g.bo) → F ≤ u ∧ u < gb.bo := fun u hu =>
      hu.elim (fun hu => by have := hN u hu; omega) fun hu => by omega
    obtain ⟨T2, d2, b2, S2, F2⟩ := sr_forkForks rc F fk _ gb gc _ ec T1 d1 (S1.hcl T1) hN1 (by omega) hf
    try dsimp only at h
    obtain ⟨⟨c0, c1⟩, gd, ed, h⟩ := bind_some h
    obtain ⟨T3, d3, b3, S3, F3⟩ := sr_forkBonds rc F bd _ gc gd _ ed T2 d2 (S2.hcl T2)
      (fun u hu => by have := hN1 u hu; omega) (by omega) hb
    have eg : g' = gd := by simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
    subst eg
    have k : ∀ u, F ≤ u → u < gb.bo → HoonMap.get g'.blocks u = HoonMap.get gb.blocks u := fun u h1 h2 =>
      (F3 u h1 (by omega)).trans (F2 u h1 h2)
    have l0 := hN o0 h0
    have l1 := hN o1 h1
    exact ⟨T3, d3, by omega, S1.trans (S2.trans S3 (by omega)) (by omega), fun u h1 h2 h3 h4 =>
      (k u h1 (by omega)).trans (F1 u h2 h3 h4), J0.keep (k o0 l0.1 (by omega)),
      J1.keep (k o1 l1.1 (by omega)), Jo.keep (k g.bo hF (by omega))⟩

theorem sr_forkForks (rc F : Nat) : ∀ (l : List (ForkE S)) (N : Nat → Prop) (g g' : Gen Map)
    (x : List (ForkE S) × List (ForkE S)), (forkForks rc l : CM Map (List (ForkE S) × List (ForkE S))) g = some (x, g') →
    TB g → g.drop = false → Hcl N g → (∀ u, N u → F ≤ u ∧ u < g.bo) → F ≤ g.bo → (∀ e ∈ forkEntries l, e.1 < F) →
    TB g' ∧ g'.drop = false ∧ g.bo ≤ g'.bo ∧ SimR N g g' ∧
      (∀ u, F ≤ u → u < g.bo → HoonMap.get g'.blocks u = HoonMap.get g.blocks u)
  | [], N, g, g', x, h, hT, hd, hc, hN, hF, he => by
    rw [forkForks] at h
    have eg : g' = g := by simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
    subst eg
    exact ⟨hT, hd, Nat.le_refl _, simR_refl hT hc, fun _ _ _ => rfl⟩
  | ((oy, y), (on, n)) :: rest, N, g, g', x, h, hT, hd, hc, hN, hF, he => by
    rw [forkForks] at h
    obtain ⟨⟨hoy, hy⟩, ⟨hon, hn⟩, hr⟩ := fb_entries_fork (E := (· < F)) he
    obtain ⟨o0ky, g1, e1, h⟩ := bind_some h
    obtain ⟨a1, bo1, bl1, d1⟩ := oo_facts e1
    obtain ⟨o1ky, g2, e2, h⟩ := bind_some h
    obtain ⟨a2, bo2, bl2, d2⟩ := oo_facts e2
    obtain ⟨o0kn, g3, e3, h⟩ := bind_some h
    obtain ⟨a3, bo3, bl3, d3⟩ := oo_facts e3
    obtain ⟨o1kn, g4, e4, h⟩ := bind_some h
    obtain ⟨a4, bo4, bl4, d4⟩ := oo_facts e4
    obtain ⟨oi2y, g5, e5, h⟩ := bind_some h
    obtain ⟨a5, bo5, bl5, d5⟩ := oo_facts e5
    obtain ⟨oi2n, g6, e6, h⟩ := bind_some h
    obtain ⟨a6, bo6, bl6, d6⟩ := oo_facts e6
    obtain ⟨u7, g7, e7, h⟩ := bind_some h
    obtain ⟨bl7, bo7, d7⟩ := copyTag_same e7
    obtain ⟨u8, g8, e8, h⟩ := bind_some h
    obtain ⟨bl8, bo8, d8⟩ := copyTag_same e8
    have bl8' : g8.blocks = g.blocks := by rw [bl8, bl7, bl6, bl5, bl4, bl3, bl2, bl1]
    have d8' : g8.drop = false := by rw [d8, d7, d6, d5, d4, d3, d2, d1, hd]
    have T8 : TB g8 := hT.mono bl8' (by omega)
    obtain ⟨⟨ly0, ly1⟩, g9, e9, h⟩ := bind_some h
    obtain ⟨T9, d9, b9, S9, F9, Jy0, Jy1, Jyo⟩ := sr_forkLoop rc F y (fun u => N u ∨ (g.bo ≤ u ∧ u < g.bo + 6))
      oi2y o0ky o1ky g8 g9 _ e9 T8 d8' (Hcl.fresh hc hT bl8' fun _ h => h.1)
      (fun u hu => hu.elim (fun hu => by have := hN u hu; omega) fun hu => by omega) (by omega) hy
      (Or.inr (by omega)) (Or.inr (by omega)) (by omega)
    try dsimp only at h
    obtain ⟨⟨ln0, ln1⟩, g10, e10, h⟩ := bind_some h
    obtain ⟨T10, d10, b10, S10, F10, Jn0, Jn1, Jno⟩ := sr_forkLoop rc F n
      (fun u => (N u ∨ (g.bo ≤ u ∧ u < g.bo + 6)) ∨ u = g8.bo) oi2n o0kn o1kn g9 g10 _ e10 T9 d9 (S9.hcl T9)
      (fun u hu => hu.elim (fun hu => hu.elim (fun hu => by have := hN u hu; omega) fun hu => by omega)
        fun hu => by omega) (by omega) hn
      (Or.inl (Or.inr (by omega))) (Or.inl (Or.inr (by omega))) (by omega)
    try dsimp only at h
    obtain ⟨py, g11, e11, h⟩ := bind_some h
    obtain ⟨bl11, -, bo11⟩ := proxy_same e11
    have d11 := proxy_drop e11
    obtain ⟨pn, g12, e12, h⟩ := bind_some h
    obtain ⟨bl12, -, bo12⟩ := proxy_same e12
    have d12 := proxy_drop e12
    obtain ⟨oi1y, g13, e13, h⟩ := bind_some h
    obtain ⟨a13, e13'⟩ := emit_eq (by rw [d12, d11, d10]) e13
    have d13 : g13.drop = false := by rw [e13']; simp only; rw [d12, d11, d10]
    obtain ⟨oi1n, g14, e14, h⟩ := bind_some h
    obtain ⟨a14, e14'⟩ := emit_eq d13 e14
    have d14 : g14.drop = false := by rw [e14']; exact d13
    have bo13 : g13.bo = g12.bo + 1 := by rw [e13']
    have bo14 : g14.bo = g13.bo + 1 := by rw [e14']
    have bl14 : g14.blocks = HoonMap.put (HoonMap.put g12.blocks g12.bo
        ⟨[], [], Termin.brz py (jmp0 o0ky) (jmp0 o1ky)⟩) g13.bo ⟨[], [], Termin.brz pn (jmp0 o0kn) (jmp0 o1kn)⟩ := by
      rw [e14']; simp only; rw [e13']
    have k14 : ∀ u, u < g10.bo → HoonMap.get g14.blocks u = HoonMap.get g10.blocks u := fun u hu => by
      rw [bl14]; simp only [HoonMap.get_put]; rw [if_neg (by omega), if_neg (by omega), bl12, bl11]
    have T12 : TB g12 := T10.mono (by rw [bl12, bl11]) (by omega)
    have T13 : TB g13 := by rw [e13']; exact TB.brz (p := py) T12 (a0 := o0ky) (a1 := o1ky) (by omega) (by omega)
    have T14 : TB g14 := by rw [e14']; exact TB.brz (p := pn) T13 (a0 := o0kn) (a1 := o1kn) (by omega) (by omega)
    obtain ⟨u15, g15, e15, h⟩ := bind_some h
    obtain ⟨by', jty, eby, fby, e15'⟩ := insertHop_eq d14 e15
    have d15 : g15.drop = false := by rw [e15']; exact d14
    have bo15 : g15.bo = g14.bo := by rw [e15']
    obtain ⟨u16, g16, e16, h⟩ := bind_some h
    obtain ⟨bn, jtn, ebn, fbn, e16'⟩ := insertHop_eq d15 e16
    have d16 : g16.drop = false := by rw [e16']; exact d15
    have bo16 : g16.bo = g15.bo := by rw [e16']
    -- the two chains: kids, `oi2`, join, `oi1` of the yes and of the no entry
    let M : Nat → Prop := fun u => N u ∨ ((g.bo ≤ u ∧ u < g.bo + 7) ∨ u = g9.bo ∨ u = g10.bo ∨ u = g10.bo + 1)
    have S8 : SimR M g g8 := simR_frame hT (Hcl.fresh hc hT rfl fun u h => by omega)
      (by omega) (fun u _ _ => by rw [bl8']) fun u h1 h2 => Or.inr (Or.inl ⟨h1, by omega⟩)
    have S89 : SimR M g8 g9 := S9.widen T9 (by omega)
      (fun u hu => hu.elim (fun hu => hu.elim Or.inl fun hu => Or.inr (Or.inl ⟨hu.1, by omega⟩))
        fun hu => Or.inr (Or.inl ⟨by omega, by omega⟩))
      fun u hu => hu.elim (fun hu => Or.inl (Or.inl (Or.inl hu))) fun hu => by
        by_cases h6 : g.bo ≤ u ∧ u < g.bo + 6
        · exact Or.inl (Or.inl (Or.inr h6))
        · by_cases h7 : u = g8.bo
          · exact Or.inl (Or.inr h7)
          · exact Or.inr (by omega)
    have S910 : SimR M g9 g10 := S10.widen T10 (by omega)
      (fun u hu => hu.elim (fun hu => hu.elim (fun hu => hu.elim Or.inl fun hu => Or.inr (Or.inl ⟨hu.1, by omega⟩))
        fun hu => Or.inr (Or.inl ⟨by omega, by omega⟩)) fun hu => Or.inr (Or.inr (Or.inl hu)))
      fun u hu => hu.elim (fun hu => Or.inl (Or.inl (Or.inl (Or.inl hu)))) fun hu => by
        by_cases h6 : g.bo ≤ u ∧ u < g.bo + 6
        · exact Or.inl (Or.inl (Or.inl (Or.inr h6)))
        · by_cases h7 : u = g8.bo
          · exact Or.inl (Or.inl (Or.inr h7))
          · by_cases h8 : u = g9.bo
            · exact Or.inl (Or.inr h8)
            · exact Or.inr (by omega)
    have S10' : SimR M g g10 := (S8.trans S89 (by omega)).trans S910 (by omega)
    have S1014 : SimR M g10 g14 := simR_frame T10 (S10'.hcl T10) (by omega)
      (fun u hu _ => k14 u hu) fun u h1 h2 => Or.inr (Or.inr (by omega))
    have S14 : SimR M g g14 := S10'.trans S1014 (by omega)
    have S15 : SimR (fun u => N u ∨ (u = g.bo + 2 ∨ u = g.bo + 3 ∨ u = g.bo + 5 ∨ u = g9.bo ∨ u = g10.bo + 1)) g g15 := by
      refine simR_insert (C := fun u => u = g.bo ∨ u = g.bo + 1 ∨ u = g.bo + 4 ∨ u = g.bo + 6 ∨ u = g10.bo)
        (g5 := g14) (g6 := g15) (ob := oy) (oi1 := oi1y) (oi2 := oi2y) (S14.congr fun u => ?_)
        (fun u h => by omega) (fun u hu hC => by
          rcases hu with hu | hu
          · have := (hN u hu).2; omega
          · omega)
        (by omega) (fun h => h.elim (fun h => by have := (hN oy h).1; omega) fun h => by omega)
        (by omega) (by omega) (by omega) eby fby ?_ bo15 (by rw [e15'])
      · constructor
        · intro hu
          rcases hu with hu | hu
          · exact Or.inl (Or.inl hu)
          · by_cases hy : u = g.bo ∨ u = g.bo + 1 ∨ u = g.bo + 4 ∨ u = g.bo + 6 ∨ u = g10.bo
            · exact Or.inr hy
            · exact Or.inl (Or.inr (by omega))
        · intro hu
          rcases hu with (hu | hu) | hu
          · exact Or.inl hu
          · exact Or.inr (by omega)
          · exact Or.inr (by omega)
      · intro u hu hu2 b' j eu hj
        rw [bl14] at eu
        simp only [HoonMap.get_put] at eu
        split at eu
        · omega
        · split at eu
          · cases eu
            simp only [finJumps, jmp0, List.mem_cons, List.not_mem_nil, or_false] at hj
            rcases hj with rfl | rfl
            · simp only; omega
            · simp only; omega
          · rw [bl12, bl11] at eu
            by_cases e0 : u = o0ky
            · subst e0
              rw [(Jy0.keep (F10 _ (by omega) (by omega) (by omega) (by omega))).there eu hj]; omega
            · by_cases e1 : u = o1ky
              · subst e1
                rw [(Jy1.keep (F10 _ (by omega) (by omega) (by omega) (by omega))).there eu hj]; omega
              · have : u = g8.bo := by omega
                subst this
                rw [(Jyo.keep (F10 _ (by omega) (by omega) (by omega) (by omega))).there eu hj]; omega
    have T15 : TB g15 := TB.ins (o1 := oi1y) (o2 := oi2y) T14 eby (by omega) (by omega) bo15 (by rw [e15'])
    have k15 : ∀ u, u ≠ oy → u ≠ oi2y → HoonMap.get g15.blocks u = HoonMap.get g14.blocks u := fun u h1 h2 => by
      rw [e15']; simp only [HoonMap.get_put]; rw [if_neg h1, if_neg h2]
    have S16 : SimR N g g16 := by
      refine simR_insert (C := fun u => u = g.bo + 2 ∨ u = g.bo + 3 ∨ u = g.bo + 5 ∨ u = g9.bo ∨ u = g10.bo + 1)
        (g5 := g15) (g6 := g16) (ob := on) (oi1 := oi1n) (oi2 := oi2n) S15
        (fun u h => by omega) (fun u hu hC => by have := (hN u hu).2; omega)
        (by omega) (fun h => by have := (hN on h).1; omega)
        (by omega) (by omega) (by omega) ebn fbn ?_ bo16 (by rw [e16'])
      intro u hu hu2 b' j eu hj
      rw [k15 u (by omega) (by omega), bl14] at eu
      simp only [HoonMap.get_put] at eu
      split at eu
      · cases eu
        simp only [finJumps, jmp0, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · simp only; omega
        · simp only; omega
      · split at eu
        · omega
        · rw [bl12, bl11] at eu
          by_cases e0 : u = o0kn
          · subst e0; rw [Jn0.there eu hj]; omega
          · by_cases e1 : u = o1kn
            · subst e1; rw [Jn1.there eu hj]; omega
            · have : u = g9.bo := by omega
              subst this; rw [Jno.there eu hj]; omega
    have T16 : TB g16 := TB.ins (o1 := oi1n) (o2 := oi2n) T15 ebn (by omega) (by omega) bo16 (by rw [e16'])
    try dsimp only at h
    obtain ⟨⟨r0, r1⟩, g17, e17, h⟩ := bind_some h
    obtain ⟨T17, d17, b17, S17, F17⟩ := sr_forkForks rc F rest N g16 g17 _ e17 T16 d16 (S16.hcl T16)
      (fun u hu => ⟨(hN u hu).1, by have := (hN u hu).2; omega⟩) (by omega) hr
    have eg : g' = g17 := by simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
    subst eg
    refine ⟨T17, d17, by omega, S16.trans S17 (by omega), fun u h1 h2 => ?_⟩
    rw [F17 u h1 (by omega), e16']
    simp only [HoonMap.get_put]
    rw [if_neg (by omega), if_neg (by omega), k15 u (by omega) (by omega), k14 u (by omega),
      F10 u h1 (by omega) (by omega) (by omega), F9 u h1 (by omega) (by omega) (by omega), bl8']

theorem sr_forkBonds (rc F : Nat) : ∀ (l : List (Nat × Lazy S)) (N : Nat → Prop) (g g' : Gen Map)
    (x : List (Nat × Lazy S) × List (Nat × Lazy S)),
    (forkBonds rc l : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) g = some (x, g') →
    TB g → g.drop = false → Hcl N g → (∀ u, N u → F ≤ u ∧ u < g.bo) → F ≤ g.bo → (∀ e ∈ bondEntries l, e.1 < F) →
    TB g' ∧ g'.drop = false ∧ g.bo ≤ g'.bo ∧ SimR N g g' ∧
      (∀ u, F ≤ u → u < g.bo → HoonMap.get g'.blocks u = HoonMap.get g.blocks u)
  | [], N, g, g', x, h, hT, hd, hc, hN, hF, he => by
    rw [forkBonds] at h
    have eg : g' = g := by simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
    subst eg
    exact ⟨hT, hd, Nat.le_refl _, simR_refl hT hc, fun _ _ _ => rfl⟩
  | (ob, lb) :: rest, N, g, g', x, h, hT, hd, hc, hN, hF, he => by
    rw [forkBonds] at h
    obtain ⟨⟨hob, hl⟩, hr⟩ := fb_entries_bond (E := (· < F)) he
    obtain ⟨o0k, g1, e1, h⟩ := bind_some h
    obtain ⟨a1, bo1, bl1, d1⟩ := oo_facts e1
    obtain ⟨o1k, g2, e2, h⟩ := bind_some h
    obtain ⟨a2, bo2, bl2, d2⟩ := oo_facts e2
    obtain ⟨oi2, g3, e3, h⟩ := bind_some h
    obtain ⟨a3, bo3, bl3, d3⟩ := oo_facts e3
    obtain ⟨u4, g4, e4, h⟩ := bind_some h
    obtain ⟨bl4, bo4, d4⟩ := copyTag_same e4
    have bl4' : g4.blocks = g.blocks := by rw [bl4, bl3, bl2, bl1]
    have d4' : g4.drop = false := by rw [d4, d3, d2, d1, hd]
    have T4 : TB g4 := hT.mono bl4' (by omega)
    obtain ⟨⟨l0, l1⟩, g5, e5, h⟩ := bind_some h
    obtain ⟨T5, d5, b5, S5, F5, J0, J1, Jo⟩ := sr_forkLoop rc F lb (fun u => N u ∨ (g.bo ≤ u ∧ u < g.bo + 3))
      oi2 o0k o1k g4 g5 _ e5 T4 d4' (Hcl.fresh hc hT bl4' fun _ h => h.1)
      (fun u hu => hu.elim (fun hu => by have := hN u hu; omega) fun hu => by omega) (by omega) hl
      (Or.inr (by omega)) (Or.inr (by omega)) (by omega)
    try dsimp only at h
    obtain ⟨p, g6, e6, h⟩ := bind_some h
    obtain ⟨bl6, -, bo6⟩ := proxy_same e6
    have d6 := proxy_drop e6
    obtain ⟨oi1, g7, e7, h⟩ := bind_some h
    obtain ⟨a7, e7'⟩ := emit_eq (by rw [d6, d5]) e7
    have bo7 : g7.bo = g6.bo + 1 := by rw [e7']
    have bl7 : g7.blocks = HoonMap.put g6.blocks g6.bo ⟨[], [], Termin.brz p (jmp0 o0k) (jmp0 o1k)⟩ := by rw [e7']
    have d7 : g7.drop = false := by rw [e7']; simp only; rw [d6, d5]
    obtain ⟨u8, g8, e8, h⟩ := bind_some h
    obtain ⟨b, jt, eb, fb, e8'⟩ := insertHop_eq d7 e8
    have bo8 : g8.bo = g7.bo := by rw [e8']
    have d8 : g8.drop = false := by rw [e8']; exact d7
    -- the chain of the entry: the kids, `oi2`, the join, `oi1`
    let M : Nat → Prop := fun u => N u ∨ ((g.bo ≤ u ∧ u < g.bo + 4) ∨ u = g6.bo)
    have S4 : SimR M g g4 := simR_frame hT (Hcl.fresh hc hT rfl fun u h => h.elim (fun h => h.1) fun h => by omega)
      (by omega) (fun u _ _ => by rw [bl4']) fun u h1 h2 => Or.inr (Or.inl ⟨h1, by omega⟩)
    have S45 : SimR M g4 g5 := S5.widen T5 (by omega)
      (fun u hu => hu.elim (fun hu => hu.elim Or.inl fun hu => Or.inr (Or.inl ⟨hu.1, by omega⟩))
        fun hu => Or.inr (Or.inl ⟨by omega, by omega⟩))
      fun u hu => hu.elim (fun hu => Or.inl (Or.inl (Or.inl hu))) fun hu => hu.elim
        (fun hu => Or.inl (if h3 : u < g.bo + 3 then Or.inl (Or.inr ⟨hu.1, h3⟩) else Or.inr (by omega)))
        fun hu => Or.inr (by omega)
    have S5' : SimR M g g5 := S4.trans S45 (by omega)
    have T6 : TB g6 := T5.mono bl6 (by omega)
    have T7 : TB g7 := by rw [e7']; exact TB.brz (p := p) T6 (a0 := o0k) (a1 := o1k) (by omega) (by omega)
    have g7k : ∀ u, u < g6.bo → HoonMap.get g7.blocks u = HoonMap.get g5.blocks u := fun u hu => by
      rw [bl7]; simp only [HoonMap.get_put]; rw [if_neg (by omega), bl6]
    have S57 : SimR M g5 g7 := simR_frame T5 (S5'.hcl T5) (by omega)
      (fun u hu _ => g7k u (by omega)) fun u h1 h2 => Or.inr (Or.inr (by omega))
    have S7 := S5'.trans S57 (by omega)
    have S8 : SimR N g g8 := by
      refine simR_insert (C := fun u => (g.bo ≤ u ∧ u < g.bo + 4) ∨ u = g6.bo) (g5 := g7) (g6 := g8) (ob := ob)
        (oi1 := oi1) (oi2 := oi2) S7
        (fun u h => h.elim (fun h => h.1) fun h => by omega) (fun u hu hC => by have := (hN u hu).2; omega)
        (by omega) (fun h => by have := (hN ob h).1; omega) (Or.inr a7) (Or.inl ⟨by omega, by omega⟩)
        (by omega) eb fb ?_ bo8 (by rw [e8'])
      intro u hu hu2 b' j eu hj
      rw [bl7] at eu
      simp only [HoonMap.get_put] at eu
      split at eu
      · rename_i hu6
        cases eu
        simp only [finJumps, jmp0, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact Or.inl ⟨by simp only; omega, by simp only; omega⟩
        · exact Or.inl ⟨by simp only; omega, by simp only; omega⟩
      · rename_i hu6
        rw [bl6] at eu
        rcases hu with ⟨hu1, hu3⟩ | hu
        · by_cases e0 : u = o0k
          · subst e0; rw [J0.there eu hj]; exact Or.inl ⟨by omega, by omega⟩
          · by_cases e1 : u = o1k
            · subst e1; rw [J1.there eu hj]; exact Or.inl ⟨by omega, by omega⟩
            · have : u = g4.bo := by omega
              subst this; rw [Jo.there eu hj]; exact Or.inl ⟨by omega, by omega⟩
        · exact absurd hu hu6
    have T8 : TB g8 := TB.ins (o1 := oi1) (o2 := oi2) T7 eb (by omega) (by omega) bo8 (by rw [e8'])
    try dsimp only at h
    obtain ⟨⟨r0, r1⟩, g9, e9, h⟩ := bind_some h
    obtain ⟨T9, d9, b9, S9, F9⟩ := sr_forkBonds rc F rest N g8 g9 _ e9 T8 d8 (S8.hcl T8)
      (fun u hu => ⟨(hN u hu).1, by have := (hN u hu).2; omega⟩) (by omega) hr
    have eg : g' = g9 := by simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
    subst eg
    refine ⟨T9, d9, by omega, S8.trans S9 (by omega), fun u h1 h2 => ?_⟩
    rw [F9 u h1 (by omega), e8']
    simp only [HoonMap.get_put]
    rw [if_neg (by omega), if_neg (by omega), g7k u (by omega), F5 u h1 (by omega) (by omega) (by omega), bl4']
end

/-- **The whole `+fork` is simulated off the three labels it makes first** (track W28e): its kids
`o0 = g.bo`, `o1 = g.bo + 1` (made by its two `+oo`, the state `g2`) and the join; every other label
it makes simulates an old one (each `+insert-hop` closes its entry's chain), so old reach does not grow
(`forkL_oldReach`). -/
theorem sr_forkL {laz : Lazy S} {rc t : Nat} {g g2 g' : Gen Map} {x : Lazy S × Lazy S}
    (h : (forkLoop rc laz t g.bo (g.bo + 1) : CM Map (Lazy S × Lazy S)) g2 = some (x, g'))
    (bl2 : g2.blocks = g.blocks) (bo2 : g2.bo = g.bo + 2) (hT : TB g) (hd : g2.drop = false)
    (he : ∀ e ∈ entries laz, e.1 < g.bo) (ht : t < g.bo) :
    TB g' ∧ g'.drop = false ∧ g.bo + 3 ≤ g'.bo ∧ SimR (fun u => g.bo ≤ u ∧ u < g.bo + 3) g g' := by
  have T2 : TB g2 := hT.mono bl2 (by omega)
  obtain ⟨T3, d3, b3, S3, -, -, -, -⟩ := sr_forkLoop rc g.bo laz (fun u => u = g.bo ∨ u = g.bo + 1)
    t g.bo (g.bo + 1) g2 g' _ h T2 hd
    (fun u b j e hj hu => by rw [bl2] at e; have := hT.tg u b j e hj; omega)
    (fun u hu => by omega) (by omega) he (Or.inl rfl) (Or.inr rfl) (by omega)
  have S2 : SimR (fun u => g.bo ≤ u ∧ u < g.bo + 3) g g2 := simR_frame hT
    (fun u b j e hj hu => by have := hT.tg u b j e hj; omega) (by omega) (fun u _ _ => by rw [bl2])
    fun u h1 h2 => ⟨h1, by omega⟩
  exact ⟨T3, d3, by omega, S2.trans (S3.widen T3 (by omega) (fun u hu => by omega) fun u hu => by
    by_cases h1 : u = g.bo ∨ u = g.bo + 1
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (by omega))) (by omega)⟩

/-- **Old reach does not grow over `+fork`** (track W28e): a path of `+fork`'s end between two labels
made before it is a path of its start. -/
theorem forkL_oldReach {nex : NextL S} {rc : Nat} {g g' : Gen Map} {x : NextL S × NextL S}
    (h : (forkL nex rc : CM Map (NextL S × NextL S)) g = some (x, g')) (hT : TB g) (hd : g.drop = false)
    (he : ∀ e ∈ entries nex.laz, e.1 < g.bo) (ht : nex.th.there < g.bo) {L a z : Nat} (ha : a < g.bo)
    (hz : z < g.bo) (p : RSince g' L a z) : RSince g L a z := by
  unfold forkL at h
  obtain ⟨o0, g1, e1, h⟩ := bind_some h
  obtain ⟨a1, bo1, bl1, d1⟩ := oo_facts e1
  obtain ⟨o1, g2, e2, h⟩ := bind_some h
  obtain ⟨a2, bo2, bl2, d2⟩ := oo_facts e2
  split at h
  · cases h
  obtain ⟨⟨l0, l1⟩, g3, e3, h⟩ := bind_some h
  have eg : g' = g3 := by simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
  subst eg
  rw [a1, a2, bo1] at e3
  exact (sr_forkL e3 (by rw [bl2, bl1]) (by omega) hT (by rw [d2, d1, hd]) he ht).2.2.2.old_reach ha (by omega) p hz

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
#check @Hcl
#check @SimE
#check @SimP
#check @SimR
#check @SimE.lift
#check @SimR.old_reach
#check @SimR.hcl
#check @SimR.trans
#check @SimR.congr
#check @SimR.grow
#check @simR_frame
#check @simR_insert
#check @TB.mono
#check @TB.put
#check @JTo
#check @oo_eq
#check @copyTag_same
#check @proxy_drop
#check @emir_eq
#check @emit_eq
#check @insertHop_eq
#check @forkNeedGo_same
#check @sr_forkNeed
#check @oo_facts
#check @simR_refl
#check @Hcl.fresh
#check @SimR.widen
#check @JTo.there
#check @TB.ins
#check @TB.brz
#check @sr_forkLoop
#check @sr_forkForks
#check @sr_forkBonds
#check @sr_forkL
#check @forkL_oldReach
#check @RSince.lt
#check @BG.tb
#check @oldF_of_simR

end Comp
end SkaModel
end Formalization
