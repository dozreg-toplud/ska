import lemmas.Ska.OptKidMid
import lemmas.Ska.OptKidRub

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
* **The test residual at its two cases** (`kidAt_edge_back`, `MidTestSide`, `midTestFirst_of_side`): a lift's first
  step fails at a block without a kid only at a decided side or at a COPY kid guarded on a relay.
* **No kept path, a kid** (`exU_of_noKept`, acyclic): the union excludes every edge out of a reachable block that no
  kept path reaches (an ORPHAN above it), so a kept after-edge out of a reachable block has a kept lift
  (`mid_lastEdge`), and an ORPHAN that is not bypassable goes over (`mid_orphan`, `mid_kid_orphan`).
* **The top** (`midKey_ExU_open`): `MidKey` over the unions before and after from the OPEN cases at each level: the
  kid transport at a DIRECT or COPY kid or a bypassable ORPHAN (it needs the `Src` transport), and `MidTestSide`.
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

/-- **A kid at the target `G` of a kept edge out of `P`** (track O50h) is a kid at `P`, or `G` is on a test side of
`P` and either `P` knows the test's other side (a DIRECT kid at `G`, or a COPY kid at `G` whose `~` edges are
excluded: `Src.copy`, or its join is an ORPHAN above `P`), or a COPY kid with its guard at `G` (the kid `G` itself, or
a guard side `G` of `P`'s test). -/
theorem kidAt_edge_back {one pz cp : Bool} (hcp : cp = true) {P G : Nat} {bP : Blob} {j : Jmp} (hRP : Reach bl P)
    (hb : HoonMap.get bl P = some bP) (hj : j ∈ getJmps bP.fin) (he : j.there = G) (hn : ¬ ex P G)
    (h : KidAt bl ex one pz cp G) :
    KidAt bl ex one pz cp P ∨ (∃ s v, TestSide true s (1 - v) G bP.fin ∧ Src bl ex one pz cp P s v) ∨
      ((∃ c w, TestSide true c w G bP.fin) ∧ ∃ K, KidCopy bl ex one pz cp K G) := by
  have hq : ∀ q bq, OnlyPred bl ex G q → HoonMap.get bl q = some bq → q = P ∧ bq = bP := by
    intro q bq hO hbq
    have e := onlyPred_kept hO hRP hb hj he hn
    subst e
    rw [hb] at hbq; cases hbq
    exact ⟨rfl, rfl⟩
  obtain ⟨K, hKG, hk⟩ := h
  by_cases e : K = G
  · rcases hk with ⟨q, bq, s, v, -, hbq, hO, hT, hs⟩ | hc | ⟨-, -, hKe⟩
    · obtain ⟨rfl, rfl⟩ := hq q bq (e ▸ hO) hbq
      exact Or.inr (Or.inl ⟨s, v, e ▸ hT, hs⟩)
    · obtain ⟨q, bq, s, v, J, bJ, kk, hJ0, hRq, hbq, hO, hT, hdJ, hbJ, hkk, hval, hsig⟩ := hc
      obtain ⟨rfl, rfl⟩ := hq q bq (e ▸ hO) hbq
      rcases hsig with h0 | hg
      · by_cases hv : ∃ E0 u0, EdgeIn bl J kk E0 (some u0) ∧ ¬ ex E0 J
        · obtain ⟨E0, u0, hE0, hn0⟩ := hv
          exact Or.inr (Or.inl ⟨s, v, e ▸ hT, Src.copy hcp hJ0 hdJ hbJ hkk h0 hE0 (hval E0 u0 hE0 hn0) hval⟩)
        · refine Or.inl ⟨J, dom_kept hdJ, Or.inr (Or.inr ⟨hJ0, kg_dom_reach hdJ hRq, ?_⟩)⟩
          intro p b' j' hRp hbp hj' he'
          cases ha : (j'.args[kk]?).join with
          | none => exact h0 p ⟨b', j', hRp, hbp, hj', he', ha⟩
          | some u => exact Classical.byContradiction fun hn' => hv ⟨p, u, ⟨b', j', hRp, hbp, hj', he', ha⟩, hn'⟩
      · exact Or.inr (Or.inr ⟨⟨s, 1 - v, e ▸ hT⟩, K, ⟨q, bq, s, v, J, bJ, kk, hJ0, hRq, hbq, hO, hT, hdJ, hbJ, hkk,
          hval, Or.inr hg⟩⟩)
    · exact absurd (hKe P bP j hRP hb hj (e ▸ he)) (e ▸ hn)
  · have hKP := keptDom_back hKG e hb hj he hn
    rcases hk with hk | ⟨q, bq, s, v, J, bJ, kk, hJ0, hRq, hbq, hO, hT, hdJ, hbJ, hkk, hval, hsig⟩ | hk
    · exact Or.inl ⟨K, hKP, Or.inl hk⟩
    · rcases hsig with h0 | ⟨L, X, bX, c, w, hL, hOX, hRX, hJX, hbX, hTX, hkn⟩
      · exact Or.inl ⟨K, hKP, Or.inr (Or.inl ⟨q, bq, s, v, J, bJ, kk, hJ0, hRq, hbq, hO, hT, hdJ, hbJ, hkk, hval,
          Or.inl h0⟩)⟩
      · by_cases eL : L = G
        · subst eL
          obtain ⟨rfl, rfl⟩ := hq X bX hOX hbX
          exact Or.inr (Or.inr ⟨⟨c, w, hTX⟩, K, ⟨q, bq, s, v, J, bJ, kk, hJ0, hRq, hbq, hO, hT, hdJ, hbJ, hkk, hval,
            Or.inr ⟨L, _, _, c, w, hL, hOX, hRX, hJX, hbX, hTX, hkn⟩⟩⟩)
        · exact Or.inl ⟨K, hKP, Or.inr (Or.inl ⟨q, bq, s, v, J, bJ, kk, hJ0, hRq, hbq, hO, hT, hdJ, hbJ, hkk, hval,
            Or.inr ⟨L, X, bX, c, w, keptDom_back hL eL hb hj he hn, hOX, hRX, hJX, hbX, hTX, hkn⟩⟩)⟩
    · exact Or.inl ⟨K, hKP, Or.inr (Or.inr hk)⟩

end back

section chain
variable {bl : Map Blob} {one cp : Bool} {k : Nat}

/-- An empty chain ends where it starts. -/
theorem sskChain_nil {x m : Nat} {l : List Nat} (h : SskChain bl x l m) (hl : l = []) : x = m := by
  cases h with
  | refl => rfl
  | step _ _ _ _ _ => simp at hl

/-- **A chain of relays out of a block without a kid at level `k` keeps its edges at level `k + 1`**: an edge out
of a relay is excluded only by the kid rule (`kg_dead_hop`), and a kid at the next relay moves back
(`kidAt_hop_back`). -/
theorem chain_kept {x : Nat} {l : List Nat} {m : Nat} (hc : SskChain bl x l m) :
    Reach bl x → ¬ KidAt bl (ExN bl one cp ge k) one false cp x → ∀ rest,
      KeptPath (ExN bl one cp ge (k + 1)) (x :: rest) → KeptPath (ExN bl one cp ge (k + 1)) (m :: (l ++ rest)) := by
  induction hc with
  | refl x => intro _ _ rest h; simpa using h
  | @step x bx t l m hx _ ht _ _ ih =>
    intro hR hK rest h
    have hj : t ∈ getJmps bx.fin := by rw [ht]; simp [getJmps]
    have hn1 : ¬ ExN bl one cp ge (k + 1) x t.there := fun hx' => hK (kg_dead_hop hx' hx ht)
    have hK1 : ¬ KidAt bl (ExN bl one cp ge k) one false cp t.there := fun h' =>
      hK (kidAt_hop_back hR hx ht rfl (fun hx' => hn1 (exN_succ k _ _ hx')) h')
    have := ih (Reach.jump hR hx hj) hK1 (x :: rest) (keptPath_cons.mpr ⟨hn1, h⟩)
    simpa using this

/-- **A lift is kept at level `k + 1`** when its first edge is and its first target has no kid at level `k`. -/
theorem lift_kept {P : Nat} {bP : Blob} {j : Jmp} {l : List Nat} {Y' : Nat} (hRP : Reach bl P)
    (hb : HoonMap.get bl P = some bP) (hj : j ∈ getJmps bP.fin) (hl : SskChain bl j.there l Y')
    (hn : ¬ ExN bl one cp ge (k + 1) P j.there) (hK : ¬ KidAt bl (ExN bl one cp ge k) one false cp j.there) :
    KeptPath (ExN bl one cp ge (k + 1)) (Y' :: (l ++ [P])) :=
  chain_kept hl (Reach.jump hRP hb hj) hK [P] (keptPath_cons.mpr ⟨hn, trivial⟩)

end chain

section orphan
variable {bl : Map Blob} {ex : Nat → Nat → Prop}

/-- **A reachable block that no kept path reaches has an ORPHAN above it** (track O50h; acyclic maps): its kept
predecessors climb in rank to a block other than `0` whose every edge in is excluded. -/
theorem exists_orphan (ha : Acyclic bl) {x : Nat} (hR : Reach bl x)
    (hn : ¬ ∃ π, BPath bl (x :: π) ∧ KeptPath ex (x :: π)) : ∃ K, KidOrphan bl ex K := by
  obtain ⟨ρ, hρ⟩ := ha
  have common : ∀ x, Reach bl x → (¬ ∃ π, BPath bl (x :: π) ∧ KeptPath ex (x :: π)) →
      (∀ p, Reach bl p → ρ x < ρ p → (¬ ∃ π, BPath bl (p :: π) ∧ KeptPath ex (p :: π)) → ∃ K, KidOrphan bl ex K) →
      ∃ K, KidOrphan bl ex K := by
    intro x hR hn ih
    by_cases hx0 : x = 0
    · subst hx0; exact absurd ⟨[], BPath.start, trivial⟩ hn
    by_cases hall : ∀ p b j, Reach bl p → HoonMap.get bl p = some b → j ∈ getJmps b.fin → j.there = x → ex p x
    · exact ⟨x, hx0, hR, hall⟩
    · have : ∃ p b j, Reach bl p ∧ HoonMap.get bl p = some b ∧ j ∈ getJmps b.fin ∧ j.there = x ∧ ¬ ex p x :=
        Classical.byContradiction fun hno => hall fun p b j hRp hb hj he =>
          Classical.byContradiction fun hnx => hno ⟨p, b, j, hRp, hb, hj, he, hnx⟩
      obtain ⟨p, b, j, hRp, hb, hj, he, hnx⟩ := this
      refine ih p hRp (he ▸ hρ p b j hb hj) fun ⟨π, hπ, hk⟩ => hn ⟨p :: π, he ▸ BPath.step hπ hb hj, ?_⟩
      exact keptPath_cons.mpr ⟨hnx, hk⟩
  suffices h : ∀ n x, ρ 0 - ρ x ≤ n → Reach bl x → (¬ ∃ π, BPath bl (x :: π) ∧ KeptPath ex (x :: π)) →
      ∃ K, KidOrphan bl ex K from h _ x (Nat.le_refl _) hR hn
  intro n
  induction n with
  | zero =>
    intro x hx hR hn
    refine common x hR hn fun p hRp hlt _ => ?_
    have := kc_rank_reach hρ hRp
    omega
  | succ n ih =>
    intro x hx hR hn
    refine common x hR hn fun p hRp hlt hnp => ih p ?_ hRp hnp
    have := kc_rank_reach hρ hRp
    omega

/-- **A reachable block that no kept path reaches has a kid** (an ORPHAN above it; its kept domination is empty). -/
theorem kidAt_of_noKept {one pz cp : Bool} (ha : Acyclic bl) {x : Nat} (hR : Reach bl x)
    (hn : ¬ ∃ π, BPath bl (x :: π) ∧ KeptPath ex (x :: π)) : KidAt bl ex one pz cp x :=
  let ⟨K, hK⟩ := exists_orphan ha hR hn
  ⟨K, fun π hπ hk => absurd ⟨π, hπ, hk⟩ hn, Or.inr (Or.inr hK)⟩

/-- **The union excludes every edge out of a reachable block that no kept path reaches** (acyclic maps). -/
theorem exU_of_noKept {one cp : Bool} (ha : Acyclic bl) {P Y : Nat} (hR : Reach bl P)
    (hn : ¬ ∃ π, BPath bl (P :: π) ∧ KeptPath (ExU bl one cp ge) (P :: π)) : ExU bl one cp ge P Y :=
  exU_kid (kidAt_of_noKept ha hR hn)

end orphan

section relay
variable {bl : Map Blob}

/-- The last relay of a chain hops to its end. -/
theorem sskChain_last : ∀ {x m y : Nat} {l : List Nat}, SskChain bl x (y :: l) m →
    ∃ b t, HoonMap.get bl y = some b ∧ b.fin = Termin.hop t ∧ t.there = m ∧ SskChain bl x l y := by
  intro x m y l h
  generalize e : y :: l = L at h
  induction h generalizing y l with
  | refl => cases e
  | @step x bx t l1 m hx hbd ht hp hc ih =>
    cases l1 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨bx, t, hx, ht, sskChain_nil hc rfl, SskChain.refl _⟩
    | cons z l2 =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨b, t', hb, hf, he, hc'⟩ := ih rfl
      exact ⟨b, t', hb, hf, he, SskChain.step hx hbd ht hp hc'⟩

end relay

section midpred
variable {fuel : Nat} {bl bl' : Map Blob}

/-- **A kept after-edge has a kept last edge before** (track O50h): a kept after-edge `p → Y'` out of a reachable
block (it has a kept path after, `hnk`: the union excludes the edges of the others, `exU_of_noKept`), into a block
that is not `dead`, lifts by the key step; the lift's last edge `Z → Y'` is kept before, and `Z` is `p` or a relay
(`SskByp`: track O50m, the chain's last block, `ssk_chain_byp`). -/
theorem mid_lastEdge (hM : MidBlocks fuel bl bl') {ex ex' : Nat → Nat → Prop} {dead : Nat → Prop}
    (hkey : MidKey bl bl' ex ex' dead)
    (hnk : ∀ P Y, Reach bl' P → (¬ ∃ π, BPath bl' (P :: π) ∧ KeptPath ex' (P :: π)) → ex' P Y)
    {p : Nat} {b' : Blob} {j' : Jmp} (hRp : Reach bl' p) (hb : HoonMap.get bl' p = some b')
    (hj : j' ∈ getJmps b'.fin) (hn : ¬ ex' p j'.there) (hd : ¬ dead j'.there) :
    ∃ Z bZ jZ, Reach bl Z ∧ HoonMap.get bl Z = some bZ ∧ jZ ∈ getJmps bZ.fin ∧ jZ.there = j'.there ∧
      ¬ ex Z j'.there ∧ (Z = p ∨ SskByp bl Z) := by
  have hk : ∃ π, BPath bl' (p :: π) ∧ KeptPath ex' (p :: π) :=
    Classical.byContradiction fun h' => hn (hnk p _ hRp h')
  obtain ⟨bP, j, l, hbP, hj0, hl, hkl⟩ := hkey p b' j' hk hb hj hn hd
  have hRP : Reach bl p := ssk_mid_reach hM hRp
  cases l with
  | nil => exact ⟨p, bP, j, hRP, hbP, hj0, sskChain_nil hl rfl, (keptPath_cons.mp hkl).1, Or.inl rfl⟩
  | cons y l0 =>
    obtain ⟨by', t, hby, hft, hty, hc0⟩ := sskChain_last hl
    exact ⟨y, by', t, ssk_chain_reach hc0 (Reach.jump hRP hbP hj0), hby, by rw [hft]; simp [getJmps], hty,
      (keptPath_cons.mp hkl).1, Or.inr (ssk_chain_byp hl y List.mem_cons_self)⟩

/-- **The only kept predecessor goes over** (track O50h) when it ends in no hop, unless `L` is `dead` after
(`mid_lastEdge`: the kept last edge before into `L` leaves `X`, and a relay ends in a hop). -/
theorem mid_onlyPred (hM : MidBlocks fuel bl bl') {ex ex' : Nat → Nat → Prop} {dead : Nat → Prop}
    (hkey : MidKey bl bl' ex ex' dead)
    (hnk : ∀ P Y, Reach bl' P → (¬ ∃ π, BPath bl' (P :: π) ∧ KeptPath ex' (P :: π)) → ex' P Y)
    {L X : Nat} (h : OnlyPred bl ex L X) (hX : ∀ bX t, HoonMap.get bl X = some bX → bX.fin ≠ Termin.hop t)
    (hL : ¬ dead L) : OnlyPred bl' ex' L X := by
  intro p b' j' hRp hb hj he hn
  subst he
  obtain ⟨Z, bZ, jZ, hRZ, hbZ, hjZ, heZ, hnZ, hZ⟩ := mid_lastEdge hM hkey hnk hRp hb hj hn hL
  have e := h Z bZ jZ hRZ hbZ hjZ heZ hnZ
  rcases hZ with e' | ⟨bZ', t, hbZ', -, ht, -⟩
  · exact e'.symm.trans e
  · rw [hbZ] at hbZ'
    cases hbZ'
    exact absurd ht (hX bZ t (e ▸ hbZ))

/-- **An ORPHAN goes over** (track O50h) when it is reachable after and not `dead` there (`mid_lastEdge`: a kept
edge into it after has a kept last edge before). -/
theorem mid_orphan (hM : MidBlocks fuel bl bl') {ex ex' : Nat → Nat → Prop} {dead : Nat → Prop}
    (hkey : MidKey bl bl' ex ex' dead)
    (hnk : ∀ P Y, Reach bl' P → (¬ ∃ π, BPath bl' (P :: π) ∧ KeptPath ex' (P :: π)) → ex' P Y)
    {K : Nat} (h : KidOrphan bl ex K) (hRK : Reach bl' K) (hK : ¬ dead K) : KidOrphan bl' ex' K := by
  refine ⟨h.1, hRK, fun p b' j' hRp hb hj he => Classical.byContradiction fun hn => ?_⟩
  subst he
  obtain ⟨Z, bZ, jZ, hRZ, hbZ, hjZ, heZ, hnZ, -⟩ := mid_lastEdge hM hkey hnk hRp hb hj hn hK
  exact hnZ (h.2.2 Z bZ jZ hRZ hbZ hjZ heZ)

/-- **The kid transport at an ORPHAN that is not bypassable** (track O50h): a block a kept path reaches after,
kept-dominated before by such an ORPHAN, has a kid after over the union (the ORPHAN itself, `mid_keptDom`,
`mid_orphan`; acyclic after, `exU_of_noKept`). -/
theorem mid_kid_orphan (hM : MidBlocks fuel bl bl') {ex : Nat → Nat → Prop} {one cp : Bool} (ha : Acyclic bl')
    (hkey : MidKey bl bl' ex (ExU bl' one cp ge) (KidAt bl' (ExU bl' one cp ge) one false cp))
    {K G : Nat} (hKG : KeptDom bl ex K G) (hK : KidOrphan bl ex K) (hKb : ¬ SskByp bl K)
    (hG : ∃ π, BPath bl' (G :: π) ∧ KeptPath (ExU bl' one cp ge) (G :: π)) :
    KidAt bl' (ExU bl' one cp ge) one false cp G := by
  by_cases hdG : KidAt bl' (ExU bl' one cp ge) one false cp G
  · exact hdG
  have hd' := mid_keptDom hM (fun _ _ h => exU_kid h) hkey hKG hKb hdG
  obtain ⟨π, hπ, hk⟩ := hG
  have hRK : Reach bl' K := ssk_bpath_reach hπ K (hd' π hπ hk)
  by_cases hdK : KidAt bl' (ExU bl' one cp ge) one false cp K
  · exact kidAt_dom hdK hd'
  exact ⟨K, hd', Or.inr (Or.inr (mid_orphan hM hkey (fun P Y hR hn => exU_of_noKept ha hR hn) hK hRK hdK))⟩

end midpred

section mid
variable {fuel : Nat} {bl bl' : Map Blob}

/-- **The test residual of the key step at level `k + 1`** (track O50h): at a block `P` that ends in no hop and has
no kid at level `k`, a kept after-edge `P → Y'` (out of a block a kept path reaches after, into a block that is not
`dead`) has a jump of `P` rewriting to `Y'` whose edge level `k + 1` keeps and whose target has no kid at level `k`
(then its whole lift is kept, `lift_kept`). -/
def MidTestFirst (bl bl' : Map Blob) (one cp ge : Bool) (k : Nat) (ex' : Nat → Nat → Prop) (dead : Nat → Prop) :
    Prop :=
  ∀ P b' j', (∃ π, BPath bl' (P :: π) ∧ KeptPath ex' (P :: π)) → HoonMap.get bl' P = some b' →
    j' ∈ getJmps b'.fin → ¬ ex' P j'.there → ¬ dead j'.there → ¬ KidAt bl (ExN bl one cp ge k) one false cp P →
    (∀ bP t, HoonMap.get bl P = some bP → bP.fin ≠ Termin.hop t) →
    ∃ bP j l, HoonMap.get bl P = some bP ∧ j ∈ getJmps bP.fin ∧ SskChain bl j.there l j'.there ∧
      ¬ ExN bl one cp ge (k + 1) P j.there ∧ ¬ KidAt bl (ExN bl one cp ge k) one false cp j.there

/-- **The step of the key step's level induction** (track O50h): `MidKey` at level `k + 1` from the kid transport
at level `k` (a block a kept path reaches after, with a kid at level `k` before, is `dead` after) and the test residual.  At a
block that ends in a hop the lift is unique and kept: the block has no kid at level `k` (it would be `dead` after,
and its edge excluded), so neither has its target (`kidAt_hop_back`). -/
theorem midKey_succ (hM : MidBlocks fuel bl bl') {one cp : Bool} {k : Nat} {ex' : Nat → Nat → Prop}
    {dead : Nat → Prop} (hdE : ∀ Y Z, dead Y → ex' Y Z)
    (hKT : ∀ G, (∃ π, BPath bl' (G :: π) ∧ KeptPath ex' (G :: π)) → KidAt bl (ExN bl one cp ge k) one false cp G →
      dead G)
    (hT : MidTestFirst bl bl' one cp ge k ex' dead) : MidKey bl bl' (ExN bl one cp ge (k + 1)) ex' dead := by
  intro P b' j' hπ hb hj hn hd
  have hRP' : Reach bl' P := by
    obtain ⟨π, hπ', -⟩ := hπ
    exact ssk_bpath_reach hπ' P List.mem_cons_self
  have hRP : Reach bl P := ssk_mid_reach hM hRP'
  have hKP : ¬ KidAt bl (ExN bl one cp ge k) one false cp P := fun h => hn (hdE _ _ (hKT P hπ h))
  obtain ⟨bP, f', hbP, hf, rfl⟩ := hM.back hb
  by_cases hhop : ∃ t, bP.fin = Termin.hop t
  · obtain ⟨t, ht⟩ := hhop
    obtain ⟨j, hj0, l, hl⟩ := (ssk_mfin hf).1 _ hj
    have hjt : j = t := by rw [ht] at hj0; simpa [getJmps] using hj0
    subst hjt
    have hn1 : ¬ ExN bl one cp ge (k + 1) P j.there := fun hx => hKP (kg_dead_hop hx hbP ht)
    have hK1 : ¬ KidAt bl (ExN bl one cp ge k) one false cp j.there := fun h =>
      hKP (kidAt_hop_back hRP hbP ht rfl (fun hx => hn1 (exN_succ k _ _ hx)) h)
    exact ⟨bP, j, l, hbP, hj0, hl, lift_kept hRP hbP hj0 hl hn1 hK1⟩
  · obtain ⟨bP', j, l, hbP', hj0, hl, hn1, hK1⟩ := hT P _ j' hπ hb hj hn hd hKP (fun bP0 t hb0 => by
      rw [hbP] at hb0; cases hb0; exact fun e => hhop ⟨t, e⟩)
    exact ⟨bP', j, l, hbP', hj0, hl, lift_kept hRP hbP' hj0 hl hn1 hK1⟩

/-- **The level induction** (track O50h): `MidKey` at every level, from the kid transport and the test residual
at each level given `MidKey` there. -/
theorem midKey_levels (hM : MidBlocks fuel bl bl') {one cp : Bool} {ex' : Nat → Nat → Prop} {dead : Nat → Prop}
    (hdE : ∀ Y Z, dead Y → ex' Y Z)
    (hKT : ∀ k, MidKey bl bl' (ExN bl one cp ge k) ex' dead →
      ∀ G, (∃ π, BPath bl' (G :: π) ∧ KeptPath ex' (G :: π)) → KidAt bl (ExN bl one cp ge k) one false cp G → dead G)
    (hT : ∀ k, MidKey bl bl' (ExN bl one cp ge k) ex' dead → MidTestFirst bl bl' one cp ge k ex' dead) :
    ∀ k, MidKey bl bl' (ExN bl one cp ge k) ex' dead
  | 0 => midKey_zero hM
  | k + 1 => let ih := midKey_levels hM hdE hKT hT k
    midKey_succ hM hdE (hKT k ih) (hT k ih)

/-- **`MidKey` over the union of the levels before** from the kid transport and the test residual. -/
theorem midKey_ExU (hM : MidBlocks fuel bl bl') {one cp : Bool} {ex' : Nat → Nat → Prop} {dead : Nat → Prop}
    (hdE : ∀ Y Z, dead Y → ex' Y Z)
    (hKT : ∀ k, MidKey bl bl' (ExN bl one cp ge k) ex' dead →
      ∀ G, (∃ π, BPath bl' (G :: π) ∧ KeptPath ex' (G :: π)) → KidAt bl (ExN bl one cp ge k) one false cp G → dead G)
    (hT : ∀ k, MidKey bl bl' (ExN bl one cp ge k) ex' dead → MidTestFirst bl bl' one cp ge k ex' dead) :
    MidKey bl bl' (ExU bl one cp ge) ex' dead :=
  midKey_union hM (midKey_levels hM hdE hKT hT)

/-- **A lift's first step fails only at a decided side or at a COPY guard on a relay** (track O50h): the test
residual's cases.  `SideBad` at the jump `j` of `P` (chain `l` to the target after): `P` knows the other side of a
test that has `j.there` on its side `d` (the test rule of level `k + 1`), or `j.there` is a relay (`l ≠ []`) whose
kid at level `k` is a COPY kid with its guard there, `P`'s edge into it kept at level `k + 1`, on a test side of
`P` (O50d's `witCopyRelay`); with `ge` (track O50k), or `P → j.there` is a COPY guard as an edge (`GuardEdge`). -/
def SideBad (bl : Map Blob) (one cp ge : Bool) (k P : Nat) (bP : Blob) (j : Jmp) (l : List Nat) : Prop :=
  (∃ r d, TestSide true r d j.there bP.fin ∧ Src bl (ExN bl one cp ge k) one false cp P r (1 - d)) ∨
  (l ≠ [] ∧ ¬ ExN bl one cp ge (k + 1) P j.there ∧ KidAt bl (ExN bl one cp ge k) one false cp j.there ∧
    (∃ c w, TestSide true c w j.there bP.fin) ∧ ∃ K, KidCopy bl (ExN bl one cp ge k) one false cp K j.there) ∨
  (ge = true ∧ GuardEdge bl (ExN bl one cp ge k) one cp P j.there)

/-- **The test residual, at its two cases** (track O50h): at a block `P` with no kid at level `k`, a kept
after-edge `P → Y'` (out of a block a kept path reaches after, into a block that is not `dead`) does not have
`SideBad` at every jump of `P` rewriting to `Y'`. -/
def MidTestSide (bl bl' : Map Blob) (one cp ge : Bool) (k : Nat) (ex' : Nat → Nat → Prop) (dead : Nat → Prop) :
    Prop :=
  ∀ P bP b' j', (∃ π, BPath bl' (P :: π) ∧ KeptPath ex' (P :: π)) → HoonMap.get bl' P = some b' →
    j' ∈ getJmps b'.fin → ¬ ex' P j'.there → ¬ dead j'.there → HoonMap.get bl P = some bP →
    ¬ KidAt bl (ExN bl one cp ge k) one false cp P →
    (∀ j l, j ∈ getJmps bP.fin → SskChain bl j.there l j'.there → SideBad bl one cp ge k P bP j l) → False

/-- **The test residual from its two cases** (track O50h; COPY decisions on): a lift whose first edge is excluded
at level `k + 1` is decided at `P` (`P` has no kid); one whose first target has a kid at level `k` has a relay
there (else the target after is `dead`, by the kid transport), and the kid is a COPY kid guarded there
(`kidAt_edge_back`: a kid above `P` or a decided side otherwise). -/
theorem midTestFirst_of_side (hM : MidBlocks fuel bl bl') {one cp : Bool} (hcp : cp = true) {k : Nat}
    {ex' : Nat → Nat → Prop} {dead : Nat → Prop}
    (hKT : ∀ G, (∃ π, BPath bl' (G :: π) ∧ KeptPath ex' (G :: π)) → KidAt bl (ExN bl one cp ge k) one false cp G →
      dead G)
    (hS : MidTestSide bl bl' one cp ge k ex' dead) : MidTestFirst bl bl' one cp ge k ex' dead := by
  intro P b' j' hπ hb hj hn hd hKP _
  have hRP' : Reach bl' P := by
    obtain ⟨π, hπ', -⟩ := hπ
    exact ssk_bpath_reach hπ' P List.mem_cons_self
  have hRP : Reach bl P := ssk_mid_reach hM hRP'
  have hkY : ∃ π, BPath bl' (j'.there :: π) ∧ KeptPath ex' (j'.there :: π) := by
    obtain ⟨π, hπ', hk⟩ := hπ
    exact ⟨P :: π, BPath.step hπ' hb hj, keptPath_cons.mpr ⟨hn, hk⟩⟩
  obtain ⟨bP, f', hbP, hf, rfl⟩ := hM.back hb
  refine Classical.byContradiction fun hno => hS P bP _ j' hπ hb hj hn hd hbP hKP fun j l hj0 hl => ?_
  by_cases hx : ExN bl one cp ge (k + 1) P j.there
  · rcases hx with hx | ⟨bP', r, d, -, hb', hT, hs⟩ | hG
    · exact absurd hx hKP
    · rw [hbP] at hb'; cases hb'
      exact Or.inl ⟨r, d, hT, hs⟩
    · exact Or.inr (Or.inr hG)
  · have hK : KidAt bl (ExN bl one cp ge k) one false cp j.there :=
      Classical.byContradiction fun hK => hno ⟨bP, j, l, hbP, hj0, hl, hx, hK⟩
    cases l with
    | nil =>
      have e : j.there = j'.there := sskChain_nil hl rfl
      exact absurd (hKT _ hkY (e ▸ hK)) hd
    | cons y l =>
      rcases kidAt_edge_back hcp hRP hbP hj0 rfl (fun h => hx (exN_succ k _ _ h)) hK with
        h | ⟨s, v, hT, hs⟩ | ⟨hT, hc⟩
      · exact absurd h hKP
      · have hv := kr_src_le hs
        exact absurd (Or.inr (Or.inl ⟨bP, s, 1 - v, hRP, hbP, hT, by rw [show 1 - (1 - v) = v by omega]; exact hs⟩)) hx
      · exact Or.inr (Or.inl ⟨List.cons_ne_nil y l, hx, hK, hT, hc⟩)

/-- **`MidKey` over the union of the levels before from the kid transport and the test residual's two cases**
(track O50h; COPY decisions on). -/
theorem midKey_ExU_side (hM : MidBlocks fuel bl bl') {one cp : Bool} (hcp : cp = true) {ex' : Nat → Nat → Prop}
    {dead : Nat → Prop} (hdE : ∀ Y Z, dead Y → ex' Y Z)
    (hKT : ∀ k, MidKey bl bl' (ExN bl one cp ge k) ex' dead →
      ∀ G, (∃ π, BPath bl' (G :: π) ∧ KeptPath ex' (G :: π)) → KidAt bl (ExN bl one cp ge k) one false cp G → dead G)
    (hS : ∀ k, MidKey bl bl' (ExN bl one cp ge k) ex' dead → MidTestSide bl bl' one cp ge k ex' dead) :
    MidKey bl bl' (ExU bl one cp ge) ex' dead :=
  midKey_ExU hM hdE hKT fun k hk => midTestFirst_of_side hM hcp (hKT k hk) (hS k hk)

/-! ### The top of this track: `MidKey` over the unions from the open cases -/

/-- **The kid transport from its open cases** (track O50h): at a level `ex`, given the key step there, a block a
kept path reaches after with a kid before has a kid after over the union, when the open cases hold: a DIRECT or
COPY kid, or an ORPHAN that is bypassable (`hopen`; track M17: narrowed from any bypassable kid, the only case used
here).  The ORPHAN that is not bypassable is proved (`mid_kid_orphan`). -/
theorem mid_kid_of_open (hM : MidBlocks fuel bl bl') {ex : Nat → Nat → Prop} {one cp : Bool} (ha : Acyclic bl')
    (hkey : MidKey bl bl' ex (ExU bl' one cp ge) (KidAt bl' (ExU bl' one cp ge) one false cp))
    (hopen : ∀ G K, (∃ π, BPath bl' (G :: π) ∧ KeptPath (ExU bl' one cp ge) (G :: π)) → KeptDom bl ex K G →
      (KidDirect bl ex one false cp K ∨ KidCopy bl ex one false cp K G ∨ (KidOrphan bl ex K ∧ SskByp bl K)) →
      KidAt bl' (ExU bl' one cp ge) one false cp G)
    {G : Nat} (hG : ∃ π, BPath bl' (G :: π) ∧ KeptPath (ExU bl' one cp ge) (G :: π)) (h : KidAt bl ex one false cp G) :
    KidAt bl' (ExU bl' one cp ge) one false cp G := by
  obtain ⟨K, hKG, hk | hk | hk⟩ := h
  · exact hopen G K hG hKG (Or.inl hk)
  · exact hopen G K hG hKG (Or.inr (Or.inl hk))
  · by_cases hb : SskByp bl K
    · exact hopen G K hG hKG (Or.inr (Or.inr ⟨hk, hb⟩))
    · exact mid_kid_orphan hM ha hkey hKG hk hb hG

/-- **`MidKey` over the unions before and after, `dead` a kid after** (track O50h; COPY decisions on, acyclic
after), from the OPEN cases at each level `k`, given the key step there: the kid transport at a DIRECT or COPY kid
or a bypassable ORPHAN (`hopen`; track M17: narrowed from any bypassable kid), and the test residual's two cases
(`MidTestSide`: a decided side, a COPY guard on a relay). -/
theorem midKey_ExU_open (hM : MidBlocks fuel bl bl') {one cp : Bool} (hcp : cp = true) (ha : Acyclic bl')
    (hopen : ∀ k, MidKey bl bl' (ExN bl one cp ge k) (ExU bl' one cp ge) (KidAt bl' (ExU bl' one cp ge) one false cp) →
      ∀ G K, (∃ π, BPath bl' (G :: π) ∧ KeptPath (ExU bl' one cp ge) (G :: π)) → KeptDom bl (ExN bl one cp ge k) K G →
        (KidDirect bl (ExN bl one cp ge k) one false cp K ∨ KidCopy bl (ExN bl one cp ge k) one false cp K G ∨
          (KidOrphan bl (ExN bl one cp ge k) K ∧ SskByp bl K)) → KidAt bl' (ExU bl' one cp ge) one false cp G)
    (hS : ∀ k, MidKey bl bl' (ExN bl one cp ge k) (ExU bl' one cp ge) (KidAt bl' (ExU bl' one cp ge) one false cp) →
      MidTestSide bl bl' one cp ge k (ExU bl' one cp ge) (KidAt bl' (ExU bl' one cp ge) one false cp)) :
    MidKey bl bl' (ExU bl one cp ge) (ExU bl' one cp ge) (KidAt bl' (ExU bl' one cp ge) one false cp) :=
  midKey_ExU_side hM hcp (fun _ _ h => exU_kid h)
    (fun k hk G hG h => mid_kid_of_open hM ha hk (hopen k hk) hG h) hS

end mid

#check @keptDom_back
#check @onlyPred_kept
#check @kidAt_hop_back
#check @sskChain_nil
#check @chain_kept
#check @lift_kept
#check @MidTestFirst
#check @midKey_succ
#check @midKey_levels
#check @midKey_ExU
#check @kidAt_edge_back
#check @SideBad
#check @MidTestSide
#check @midTestFirst_of_side
#check @midKey_ExU_side
#check @exists_orphan
#check @kidAt_of_noKept
#check @exU_of_noKept
#check @sskChain_last
#check @mid_lastEdge
#check @mid_onlyPred
#check @mid_orphan
#check @mid_kid_orphan
#check @mid_kid_of_open
#check @midKey_ExU_open

end Opt
end SkaModel
end Formalization
