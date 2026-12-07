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

end Comp
end SkaModel
end Formalization
