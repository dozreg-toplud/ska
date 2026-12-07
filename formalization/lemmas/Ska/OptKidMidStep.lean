import lemmas.Ska.OptKidMid

/-!
# The step of `MidKey`'s level induction (track O50h)

`midKey_union` (`OptKidMid.lean`) reduces the key step `MidKey` over the union of the levels before to `MidKey` at
every level, and `midKey_zero` is level `0`.  This file is the STEP from level `k` to `k + 1`:

* **Back over kept edges** (`kidAt_hop_back`): a kid at the target of a kept hop is a kid at the hop's block (the
  kid is not the target itself: its one kept predecessor ends in a hop, which is no test, and it is no ORPHAN).  So a
  chain of relays (`SskChain`) out of a block without a kid at level `k` keeps its edges at level `k + 1`
  (`chain_kept`): an edge out of a relay is excluded only by the kid rule (`kg_dead_hop`).
* **The step** (`midKey_succ`): a lift whose FIRST edge level `k + 1` keeps and whose first target has no kid at
  level `k` is kept whole.  At a block `P` that ends in a hop this is the kid transport at level `k` (`P` has no kid
  before, or it is dead after and its edge is excluded after).  At a test block it is the residual `MidTestFirst`.
* **The induction** (`midKey_levels`, `midKey_ExU`): `MidKey` over the union before from the kid transport and the
  test residual at each level, both given `MidKey` at that level.
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedSectionVars false

section back
variable {bl : Map Blob} {ex : Nat → Nat → Prop}

/-- Kept domination moves back over a kept edge `P → G` to `P`, for a dominator other than `G`. -/
theorem keptDom_back {K G P : Nat} {bP : Blob} {j : Jmp} (h : KeptDom bl ex K G) (hKG : K ≠ G)
    (hb : HoonMap.get bl P = some bP) (hj : j ∈ getJmps bP.fin) (he : j.there = G) (hn : ¬ ex P G) :
    KeptDom bl ex K P := by
  intro π hπ hk
  have hB : BPath bl (G :: P :: π) := he ▸ BPath.step hπ hb hj
  rcases List.mem_cons.mp (h (P :: π) hB (keptPath_cons.mpr ⟨hn, hk⟩)) with e | hm
  · exact absurd e hKG
  · exact hm

/-- The only kept predecessor `q` of `G` is `P` when `P`'s edge into `G` is kept. -/
theorem onlyPred_kept {G q P : Nat} {bP : Blob} {j : Jmp} (hO : OnlyPred bl ex G q) (hRP : Reach bl P)
    (hb : HoonMap.get bl P = some bP) (hj : j ∈ getJmps bP.fin) (he : j.there = G) (hn : ¬ ex P G) : q = P :=
  (hO P bP j hRP hb hj he hn).symm

/-- **A kid moves back over a kept hop** (track O50h): a kid at the target `G` of the hop of a reachable block `Y`
whose edge is kept is a kid at `Y`. -/
theorem kidAt_hop_back {one pz cp : Bool} {Y G : Nat} {bY : Blob} {t : Jmp} (hRY : Reach bl Y)
    (hbY : HoonMap.get bl Y = some bY) (hf : bY.fin = Termin.hop t) (ht : t.there = G) (hn : ¬ ex Y G)
    (h : KidAt bl ex one pz cp G) : KidAt bl ex one pz cp Y := by
  have hj : t ∈ getJmps bY.fin := by rw [hf]; simp [getJmps]
  have noSide : ∀ q bq all s v, OnlyPred bl ex G q → HoonMap.get bl q = some bq → TestSide all s v G bq.fin →
      False := by
    intro q bq all s v hO hbq hT
    have e := onlyPred_kept hO hRY hbY hj ht hn
    subst e
    rw [hbY] at hbq; cases hbq
    rw [hf] at hT; simp [TestSide] at hT
  obtain ⟨K, hKG, hk⟩ := h
  by_cases e : K = G
  · subst e
    rcases hk with ⟨q, bq, s, v, -, hbq, hO, hT, -⟩ | ⟨q, bq, s, v, J, bJ, k, -, -, hbq, hO, hT, -⟩ | ⟨-, -, hKe⟩
    · exact (noSide q bq true s (1 - v) hO hbq hT).elim
    · exact (noSide q bq true s (1 - v) hO hbq hT).elim
    · exact absurd (hKe Y bY t hRY hbY hj ht) hn
  · refine ⟨K, keptDom_back hKG e hbY hj ht hn, ?_⟩
    rcases hk with hk | ⟨q, bq, s, v, J, bJ, k, hJ0, hRq, hbq, hO, hT, hdJ, hbJ, hkk, hval, hsig⟩ | hk
    · exact Or.inl hk
    · refine Or.inr (Or.inl ⟨q, bq, s, v, J, bJ, k, hJ0, hRq, hbq, hO, hT, hdJ, hbJ, hkk, hval, ?_⟩)
      rcases hsig with h0 | ⟨L, X, bX, c, w, hL, hOX, hRX, hJX, hbX, hTX, hkn⟩
      · exact Or.inl h0
      · by_cases eL : L = G
        · subst eL; exact (noSide X bX true c w hOX hbX hTX).elim
        · exact Or.inr ⟨L, X, bX, c, w, keptDom_back hL eL hbY hj ht hn, hOX, hRX, hJX, hbX, hTX, hkn⟩
    · exact Or.inr (Or.inr hk)

end back

section chain
variable {bl : Map Blob} {one cp : Bool} {k : Nat}

/-- **A chain of relays out of a block without a kid at level `k` keeps its edges at level `k + 1`**: an edge out
of a relay is excluded only by the kid rule (`kg_dead_hop`), and a kid at the next relay moves back
(`kidAt_hop_back`). -/
theorem chain_kept {x : Nat} {l : List Nat} {m : Nat} (hc : SskChain bl x l m) :
    Reach bl x → ¬ KidAt bl (ExN bl one cp k) one false cp x → ∀ rest,
      KeptPath (ExN bl one cp (k + 1)) (x :: rest) → KeptPath (ExN bl one cp (k + 1)) (m :: (l ++ rest)) := by
  induction hc with
  | refl x => intro _ _ rest h; simpa using h
  | @step x bx t l m hx _ ht _ _ ih =>
    intro hR hK rest h
    have hj : t ∈ getJmps bx.fin := by rw [ht]; simp [getJmps]
    have hn1 : ¬ ExN bl one cp (k + 1) x t.there := fun hx' => hK (kg_dead_hop hx' hx ht)
    have hK1 : ¬ KidAt bl (ExN bl one cp k) one false cp t.there := fun h' =>
      hK (kidAt_hop_back hR hx ht rfl (fun hx' => hn1 (exN_succ k _ _ hx')) h')
    have := ih (Reach.jump hR hx hj) hK1 (x :: rest) (keptPath_cons.mpr ⟨hn1, h⟩)
    simpa using this

/-- **A lift is kept at level `k + 1`** when its first edge is and its first target has no kid at level `k`. -/
theorem lift_kept {P : Nat} {bP : Blob} {j : Jmp} {l : List Nat} {Y' : Nat} (hRP : Reach bl P)
    (hb : HoonMap.get bl P = some bP) (hj : j ∈ getJmps bP.fin) (hl : SskChain bl j.there l Y')
    (hn : ¬ ExN bl one cp (k + 1) P j.there) (hK : ¬ KidAt bl (ExN bl one cp k) one false cp j.there) :
    KeptPath (ExN bl one cp (k + 1)) (Y' :: (l ++ [P])) :=
  chain_kept hl (Reach.jump hRP hb hj) hK [P] (keptPath_cons.mpr ⟨hn, trivial⟩)

end chain

section mid
variable {fuel : Nat} {bl bl' : Map Blob}

/-- **The test residual of the key step at level `k + 1`** (track O50h): at a block `P` that ends in no hop and has
no kid at level `k`, a kept after-edge `P → Y'` (out of a block a kept path reaches after, into a block that is not
`dead`) has a jump of `P` rewriting to `Y'` whose edge level `k + 1` keeps and whose target has no kid at level `k`
(then its whole lift is kept, `lift_kept`). -/
def MidTestFirst (bl bl' : Map Blob) (one cp : Bool) (k : Nat) (ex' : Nat → Nat → Prop) (dead : Nat → Prop) :
    Prop :=
  ∀ P b' j', (∃ π, BPath bl' (P :: π) ∧ KeptPath ex' (P :: π)) → HoonMap.get bl' P = some b' →
    j' ∈ getJmps b'.fin → ¬ ex' P j'.there → ¬ dead j'.there → ¬ KidAt bl (ExN bl one cp k) one false cp P →
    (∀ bP t, HoonMap.get bl P = some bP → bP.fin ≠ Termin.hop t) →
    ∃ bP j l, HoonMap.get bl P = some bP ∧ j ∈ getJmps bP.fin ∧ SskChain bl j.there l j'.there ∧
      ¬ ExN bl one cp (k + 1) P j.there ∧ ¬ KidAt bl (ExN bl one cp k) one false cp j.there

/-- **The step of the key step's level induction** (track O50h): `MidKey` at level `k + 1` from the kid transport
at level `k` (a block reachable after with a kid at level `k` before is `dead` after) and the test residual.  At a
block that ends in a hop the lift is unique and kept: the block has no kid at level `k` (it would be `dead` after,
and its edge excluded), so neither has its target (`kidAt_hop_back`). -/
theorem midKey_succ (hM : MidBlocks fuel bl bl') {one cp : Bool} {k : Nat} {ex' : Nat → Nat → Prop}
    {dead : Nat → Prop} (hdE : ∀ Y Z, dead Y → ex' Y Z)
    (hKT : ∀ G, Reach bl' G → KidAt bl (ExN bl one cp k) one false cp G → dead G)
    (hT : MidTestFirst bl bl' one cp k ex' dead) : MidKey bl bl' (ExN bl one cp (k + 1)) ex' dead := by
  intro P b' j' hπ hb hj hn hd
  have hRP' : Reach bl' P := by
    obtain ⟨π, hπ', -⟩ := hπ
    exact ssk_bpath_reach hπ' P List.mem_cons_self
  have hRP : Reach bl P := ssk_mid_reach hM hRP'
  have hKP : ¬ KidAt bl (ExN bl one cp k) one false cp P := fun h => hn (hdE _ _ (hKT P hRP' h))
  obtain ⟨bP, f', hbP, hf, rfl⟩ := hM.back hb
  by_cases hhop : ∃ t, bP.fin = Termin.hop t
  · obtain ⟨t, ht⟩ := hhop
    obtain ⟨j, hj0, l, hl⟩ := (ssk_mfin hf).1 _ hj
    have hjt : j = t := by rw [ht] at hj0; simpa [getJmps] using hj0
    subst hjt
    have hn1 : ¬ ExN bl one cp (k + 1) P j.there := fun hx => hKP (kg_dead_hop hx hbP ht)
    have hK1 : ¬ KidAt bl (ExN bl one cp k) one false cp j.there := fun h =>
      hKP (kidAt_hop_back hRP hbP ht rfl (fun hx => hn1 (exN_succ k _ _ hx)) h)
    exact ⟨bP, j, l, hbP, hj0, hl, lift_kept hRP hbP hj0 hl hn1 hK1⟩
  · obtain ⟨bP', j, l, hbP', hj0, hl, hn1, hK1⟩ := hT P _ j' hπ hb hj hn hd hKP (fun bP0 t hb0 => by
      rw [hbP] at hb0; cases hb0; exact fun e => hhop ⟨t, e⟩)
    exact ⟨bP', j, l, hbP', hj0, hl, lift_kept hRP hbP' hj0 hl hn1 hK1⟩

/-- **The level induction** (track O50h): `MidKey` at every level, from the kid transport and the test residual
at each level given `MidKey` there. -/
theorem midKey_levels (hM : MidBlocks fuel bl bl') {one cp : Bool} {ex' : Nat → Nat → Prop} {dead : Nat → Prop}
    (hdE : ∀ Y Z, dead Y → ex' Y Z)
    (hKT : ∀ k, MidKey bl bl' (ExN bl one cp k) ex' dead →
      ∀ G, Reach bl' G → KidAt bl (ExN bl one cp k) one false cp G → dead G)
    (hT : ∀ k, MidKey bl bl' (ExN bl one cp k) ex' dead → MidTestFirst bl bl' one cp k ex' dead) :
    ∀ k, MidKey bl bl' (ExN bl one cp k) ex' dead
  | 0 => midKey_zero hM
  | k + 1 => let ih := midKey_levels hM hdE hKT hT k
    midKey_succ hM hdE (hKT k ih) (hT k ih)

/-- **`MidKey` over the union of the levels before** from the kid transport and the test residual. -/
theorem midKey_ExU (hM : MidBlocks fuel bl bl') {one cp : Bool} {ex' : Nat → Nat → Prop} {dead : Nat → Prop}
    (hdE : ∀ Y Z, dead Y → ex' Y Z)
    (hKT : ∀ k, MidKey bl bl' (ExN bl one cp k) ex' dead →
      ∀ G, Reach bl' G → KidAt bl (ExN bl one cp k) one false cp G → dead G)
    (hT : ∀ k, MidKey bl bl' (ExN bl one cp k) ex' dead → MidTestFirst bl bl' one cp k ex' dead) :
    MidKey bl bl' (ExU bl one cp) ex' dead :=
  midKey_union hM (midKey_levels hM hdE hKT hT)

end mid

#check @keptDom_back
#check @onlyPred_kept
#check @kidAt_hop_back
#check @chain_kept
#check @lift_kept
#check @MidTestFirst
#check @midKey_succ
#check @midKey_levels
#check @midKey_ExU

end Opt
end SkaModel
end Formalization
