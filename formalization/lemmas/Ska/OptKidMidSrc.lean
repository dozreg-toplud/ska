import lemmas.Ska.OptKidMidStep

/-!
# The `Src` transport through `+remove-empty-middle`: its cases at blocks that are not bypassed (track O50i)

`Opt.midKey_ExU_open` (`OptKidMidStep.lean`) needs the `Src` transport `mid_src` for its DIRECT / COPY kid transport
and for `MidTestSide`.  This file proves its cases at a dominator that the pass does not bypass, with the levels after
the union `ExU bl'` and `dead` a kid after:

* **`mid_behind`**: `Behind` goes over when its side `L` is not bypassable, unless `q` is dead after or the test `X`
  has its OTHER side joined to `L` after (`mid_test`'s second case).
* **`mid_mov`**: a `%mov` goes over (its block has a body, so it is not bypassable).
* **`mid_meet_direct`**: in the meet mode `one = true`, a meet at a join `J` that is not bypassable goes over when its
  one kept predecessor `E0` ends in no hop: every kept edge into `J` after has its kept last edge from `E0`
  (`mid_lastEdge`), so `E0` is the one kept predecessor after too.
* **`joined_side`** (before the pass): `mid_behind`'s JOINED case has a kid at `X`, or `X` decided (`X` knows
  `s = v`: then `mid_behind_meet`, a meet at `L` of its one kept predecessor `X` after), or a COPY kid GUARDED at the
  first relay of `X`'s other side (open: the guard moves to the chain end, O50c 7.4).
* The coordinator's meet gap (a kept predecessor's knowledge on its own test's edge into the join) needs no new `Src`
  form at `one = true`: the join's one kept predecessor after is that test block, so it is `Src.behind` at the join.
  A form counting edge knowledge at a meet of two or more predecessors would be unsound for `+alias` (below).

EXECUTED (track O50i, `scratch-2026-12-07/track-o50i/S.lean`, `srcStep`): the plain transport (a block reachable after
and not dead after that knows `s = v` before at some level knows it after at some level; `one = true`, COPY on) holds
at every block of 11,816 random middle steps (0 misses of 14,956), and misses 4 facts of 21,045 on the one-relay
witness variants, never at a test block.  All 4 are `mid_behind`'s JOINED case: the other side of `X` was a relay
killed by a COPY kid GUARDED at the relay (O50d's `witCopyRelay`), the pass joins both sides of `X` at `L`, and
`+alias` after knows nothing of `s` at `L` (it refines only at a block with one listed predecessor, through a side
that the other does not share: `nock-compilation.hoon` 8475-8503).  So `mid_src` needs that case as an alternative.
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedSectionVars false

/-- A chain out of a block that is not bypassable is empty (`SskChain.step` makes its start `SskByp`). -/
theorem sskChain_of_not_byp {bl : Map Blob} {x m : Nat} {l : List Nat} (h : SskChain bl x l m)
    (hn : ¬ SskByp bl x) : l = [] ∧ x = m := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step hx hbd ht hp _ => exact absurd ⟨_, _, hx, hbd, ht, hp⟩ hn

/-- A block `L ≠ 0` on a kept path has a kept edge into it from a block a kept path reaches. -/
theorem keptPath_into {bl : Map Blob} {ex : Nat → Nat → Prop} : ∀ {l : List Nat}, BPath bl l → KeptPath ex l →
    ∀ L ∈ l, L ≠ 0 → ∃ p b j, (∃ π, BPath bl (p :: π) ∧ KeptPath ex (p :: π)) ∧ HoonMap.get bl p = some b ∧
      j ∈ getJmps b.fin ∧ j.there = L ∧ ¬ ex p L
  | _, BPath.start, _, L, hL, h0 => absurd (List.mem_singleton.mp hL) h0
  | _, @BPath.step _ _ _ p o b j hp hb hj, hk, L, hL, h0 => by
    rcases List.mem_cons.mp hL with rfl | hL
    · exact ⟨o, b, j, ⟨p, hp, (keptPath_cons.mp hk).2⟩, hb, hj, rfl, (keptPath_cons.mp hk).1⟩
    · exact keptPath_into hp (keptPath_cons.mp hk).2 L hL h0

/-- Two test sides of one end with different targets have values that add up to `1`. -/
theorem testSide_other {all all' : Bool} {s s' a b L Y : Nat} {f : Termin} (h1 : TestSide all s a L f)
    (h2 : TestSide all' s' b Y f) (hne : Y ≠ L) : a + b = 1 := by
  cases f with
  | brn _ z o =>
    obtain ⟨-, h1⟩ := h1
    obtain ⟨-, h2⟩ := h2
    rcases h1 with ⟨rfl, h1, -⟩ | ⟨rfl, h1, -⟩ <;> rcases h2 with ⟨rfl, h2, -⟩ | ⟨rfl, h2, -⟩
    all_goals first | rfl | exact absurd (h2.symm.trans h1) hne
  | brz _ z o =>
    obtain ⟨-, h1⟩ := h1
    obtain ⟨-, h2⟩ := h2
    rcases h1 with ⟨rfl, h1, -⟩ | ⟨-, rfl, h1, -⟩ <;> rcases h2 with ⟨rfl, h2, -⟩ | ⟨-, rfl, h2, -⟩
    all_goals first | rfl | exact absurd (h2.symm.trans h1) hne
  | _ => simp [TestSide] at h1

section mid
variable {fuel : Nat} {bl bl' : Map Blob}

/-- **`Behind` goes over** (track O50i) at a side `L` that is not bypassable, for a block `q` a kept path reaches
after: `q` lies behind the same side after, or it is dead after (`L` dead), or the test `X` has its other side
joined to `L` after (JOINED: executed, the case does lose the fact, see the file header). -/
theorem mid_behind (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) (ha : Acyclic bl') {ex : Nat → Nat → Prop}
    {one cp : Bool} (hkey : MidKey bl bl' ex (ExU bl' one cp ge) (KidAt bl' (ExU bl' one cp ge) one false cp))
    {q s v L X : Nat} {bX : Blob} (hdom : Dom bl L q) (hO : OnlyPred bl ex L X) (hRX : Reach bl X)
    (hbX : HoonMap.get bl X = some bX) (hT : TestSide false s v L bX.fin) (hLb : ¬ SskByp bl L)
    (hq : ∃ π, BPath bl' (q :: π) ∧ KeptPath (ExU bl' one cp ge) (q :: π)) :
    Behind bl' (ExU bl' one cp ge) q s v ∨ KidAt bl' (ExU bl' one cp ge) one false cp q ∨
      ∃ jo ∈ getJmps bX.fin, jo.there ≠ L ∧ ∃ lo, SskChain bl jo.there lo L := by
  have hd' : Dom bl' L q := mid_dom hM hdom hLb
  by_cases hdL : KidAt bl' (ExU bl' one cp ge) one false cp L
  · exact Or.inr (Or.inl (kidAt_dom hdL (dom_kept hd')))
  have hXh : ∀ bX' t, HoonMap.get bl X = some bX' → bX'.fin ≠ Termin.hop t := by
    intro bX' t hb' e
    rw [hbX] at hb'
    cases hb'
    rw [e] at hT
    simp [TestSide] at hT
  have hO' := mid_onlyPred hM hkey (fun P Y hR hn => exU_of_noKept ha hR hn) hO hXh hdL
  obtain ⟨f', hf, hbX'⟩ := (hM X).2 bX hbX
  obtain ⟨L', lL, hc, hT'⟩ := mid_test hf hT
  obtain ⟨-, e⟩ := sskChain_of_not_byp hc hLb
  subst e
  rcases hT' with hT' | hjo
  · left
    have hL0 : L ≠ 0 := by
      obtain ⟨ρ, hρ⟩ := hA
      obtain ⟨⟨jL, hjL, heL⟩, -⟩ := kg_side_jmp hT
      exact kc_ne_zero hρ hRX hbX hjL heL
    obtain ⟨π, hπ, hk⟩ := hq
    obtain ⟨p, b', j', ⟨π', hπ', -⟩, hb', hj', he', hn'⟩ := keptPath_into hπ hk L (hd' π hπ) hL0
    have hRp : Reach bl' p := ssk_bpath_reach hπ' p List.mem_cons_self
    have e := hO' p b' j' hRp hb' hj' he' hn'
    subst e
    exact ⟨L, p, { bX with fin := f' }, hd', hO', hRp, hbX', hT'⟩
  · exact Or.inr (Or.inr hjo)

/-- **A meet at the one kept predecessor** (track O50p, from `mid_behind_meet`): if `M ≠ 0` dominates `q`, which a
kept path reaches, and `X` is `M`'s one kept predecessor and knows `s = v`, so does `q` (meet mode `one = true`). -/
theorem meet_of_only {bl : Map Blob} {ex : Nat → Nat → Prop} {cp : Bool} {q s v M X : Nat} (hM0 : M ≠ 0)
    (hd : Dom bl M q) (hO : OnlyPred bl ex M X) (hq : ∃ π, BPath bl (q :: π) ∧ KeptPath ex (q :: π))
    (hX : Src bl ex true false cp X s v) : Src bl ex true false cp q s v := by
  obtain ⟨π, hπ, hk⟩ := hq
  obtain ⟨p, b', j', ⟨π', hπ', -⟩, hb', hj', he', hn'⟩ := keptPath_into hπ hk M (hd π hπ) hM0
  have hRp : Reach bl p := ssk_bpath_reach hπ' p List.mem_cons_self
  have e := hO p b' j' hRp hb' hj' he' hn'
  subst e
  exact Src.meet hM0 hd hRp hb' hj' he' hX
    (fun E bE j hR hb hj he hn => by rw [hO E bE j hR hb hj he hn]; exact hX)
    (fun _ E bE j hR hb hj he hn => hO E bE j hR hb hj he hn)

/-- **`Behind` goes over as a meet when the test block knows the side after** (track O50i; meet mode `one = true`):
at a side `L` that is not bypassable, if `X` knows `s = v` after, `L` is a meet of its one kept predecessor `X`
after (`mid_onlyPred`), so `q` knows `s = v` after or is dead after.  This closes `joined_side`'s second case (`X`
decided before) once `X`'s fact goes over; `mid_behind`'s JOINED case needs no test side after here. -/
theorem mid_behind_meet (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) (ha : Acyclic bl') {ex : Nat → Nat → Prop}
    {cp : Bool} (hkey : MidKey bl bl' ex (ExU bl' true cp ge) (KidAt bl' (ExU bl' true cp ge) true false cp))
    {q s v L X : Nat} {bX : Blob} (hdom : Dom bl L q) (hO : OnlyPred bl ex L X) (hRX : Reach bl X)
    (hbX : HoonMap.get bl X = some bX) (hT : TestSide false s v L bX.fin) (hLb : ¬ SskByp bl L)
    (hq : ∃ π, BPath bl' (q :: π) ∧ KeptPath (ExU bl' true cp ge) (q :: π))
    (hX : Src bl' (ExU bl' true cp ge) true false cp X s v) :
    Src bl' (ExU bl' true cp ge) true false cp q s v ∨ KidAt bl' (ExU bl' true cp ge) true false cp q := by
  have hd' : Dom bl' L q := mid_dom hM hdom hLb
  by_cases hdL : KidAt bl' (ExU bl' true cp ge) true false cp L
  · exact Or.inr (kidAt_dom hdL (dom_kept hd'))
  have hXh : ∀ bX' t, HoonMap.get bl X = some bX' → bX'.fin ≠ Termin.hop t := by
    intro bX' t hb' e
    rw [hbX] at hb'
    cases hb'
    rw [e] at hT
    simp [TestSide] at hT
  have hO' := mid_onlyPred hM hkey (fun P Y hR hn => exU_of_noKept ha hR hn) hO hXh hdL
  have hL0 : L ≠ 0 := by
    obtain ⟨ρ, hρ⟩ := hA
    obtain ⟨⟨jL, hjL, heL⟩, -⟩ := kg_side_jmp hT
    exact kc_ne_zero hρ hRX hbX hjL heL
  exact Or.inl (meet_of_only hL0 hd' hO' hq hX)

/-- **A `%mov` goes over** (track O50i): its block `D` has a body, so it is not bypassable and dominates `q` after;
the copy's source fact goes over at `D` or `D` is dead after (then so is `q`). -/
theorem mid_mov (hM : MidBlocks fuel bl bl') {ex' : Nat → Nat → Prop} {one pz cp : Bool} {q s v D u : Nat}
    {bD : Blob} (hDq : Dom bl D q) (hbD : HoonMap.get bl D = some bD) (hm : Pole.mov u s ∈ bD.body)
    (hq : ∃ π, BPath bl' (q :: π) ∧ KeptPath ex' (q :: π))
    (ih : Src bl' ex' one pz cp D u v ∨ KidAt bl' ex' one pz cp D) :
    Src bl' ex' one pz cp q s v ∨ KidAt bl' ex' one pz cp q := by
  have hnb : ¬ SskByp bl D := fun ⟨bx, _, hx, hbd, _⟩ => by
    rw [hbD] at hx
    cases hx
    rw [hbd] at hm
    cases hm
  have hd' : Dom bl' D q := mid_dom hM hDq hnb
  obtain ⟨f', -, hbD'⟩ := (hM D).2 bD hbD
  obtain ⟨π, hπ, -⟩ := hq
  have hRD : Reach bl' D := ssk_bpath_reach hπ D (hd' π hπ)
  rcases ih with h | h
  · exact Or.inl (Src.mov hRD hd' hbD' hm h)
  · exact Or.inr (kidAt_dom h (dom_kept hd'))

/-- **A meet goes over at a join that is not bypassable, from a kept predecessor that is not a relay** (track
O50i; meet mode `one = true`; track O50m: `E0` not a relay, `SskByp`, was: ends in no hop): every kept after-edge
into `J` has its kept last edge before from `E0` (`mid_lastEdge`, `h1`), and `E0` is no relay, so `E0` is the one
kept predecessor after; its fact goes over
(`ih0`: a dead `E0` would have its edge excluded after). -/
theorem mid_meet_direct (hM : MidBlocks fuel bl bl') (ha : Acyclic bl') {ex : Nat → Nat → Prop} {cp : Bool}
    (hkey : MidKey bl bl' ex (ExU bl' true cp ge) (KidAt bl' (ExU bl' true cp ge) true false cp))
    {q s v J E0 : Nat} {bE0 : Blob} (hJ0 : J ≠ 0) (hJq : Dom bl J q) (hJb : ¬ SskByp bl J)
    (hbE0 : HoonMap.get bl E0 = some bE0) (hE0h : ¬ SskByp bl E0)
    (h1 : ∀ E bE j, Reach bl E → HoonMap.get bl E = some bE → j ∈ getJmps bE.fin → j.there = J → ¬ ex E J →
      E = E0)
    (ih0 : (∃ π, BPath bl' (E0 :: π) ∧ KeptPath (ExU bl' true cp ge) (E0 :: π)) →
      Src bl' (ExU bl' true cp ge) true false cp E0 s v ∨ KidAt bl' (ExU bl' true cp ge) true false cp E0)
    (hq : ∃ π, BPath bl' (q :: π) ∧ KeptPath (ExU bl' true cp ge) (q :: π)) :
    Src bl' (ExU bl' true cp ge) true false cp q s v ∨ KidAt bl' (ExU bl' true cp ge) true false cp q := by
  have hd' : Dom bl' J q := mid_dom hM hJq hJb
  by_cases hdJ : KidAt bl' (ExU bl' true cp ge) true false cp J
  · exact Or.inr (kidAt_dom hdJ (dom_kept hd'))
  have hnk : ∀ P Y, Reach bl' P → (¬ ∃ π, BPath bl' (P :: π) ∧ KeptPath (ExU bl' true cp ge) (P :: π)) →
      ExU bl' true cp ge P Y := fun P Y hR hn => exU_of_noKept ha hR hn
  -- every kept after-edge into `J` leaves `E0`
  have hall : ∀ E b j, Reach bl' E → HoonMap.get bl' E = some b → j ∈ getJmps b.fin → j.there = J →
      ¬ ExU bl' true cp ge E J → E = E0 := by
    intro E b j hR hb hj he hn
    subst he
    obtain ⟨Z, bZ, jZ, hRZ, hbZ, hjZ, heZ, hnZ, hZ⟩ := mid_lastEdge hM hkey hnk hR hb hj hn hdJ
    have eZ := h1 Z bZ jZ hRZ hbZ hjZ heZ hnZ
    subst eZ
    rcases hZ with e | hZb
    · exact e.symm
    · exact absurd hZb hE0h
  obtain ⟨π, hπ, hk⟩ := hq
  obtain ⟨p, b', j', hkp, hb', hj', he', hn'⟩ := keptPath_into hπ hk J (hd' π hπ) hJ0
  obtain ⟨π', hπ', hk'⟩ := hkp
  have hRp : Reach bl' p := ssk_bpath_reach hπ' p List.mem_cons_self
  have e := hall p b' j' hRp hb' hj' he' hn'
  subst e
  rcases ih0 ⟨π', hπ', hk'⟩ with h | h
  · exact Or.inl (Src.meet hJ0 hd' hRp hb' hj' he' h
      (fun E bE j hR hb hj he hn => (hall E bE j hR hb hj he hn) ▸ h)
      (fun _ E bE j hR hb hj he hn => hall E bE j hR hb hj he hn))
  · exact absurd (exU_kid h) hn'

/-- **The JOINED case, before the pass** (track O50i): when the other side `jo` of the test `X` (whose side `s = v`
is the only kept way into `L` at level `k + 1`) has a relay chain to `L`, that chain holds an excluded edge, and
the reason is one of three: a kid at `X`, `X` knows `s = v` (its other side is decided), or the chain's first block
has a kid at level `k` that is a COPY kid GUARDED there, on a test side of `X` (O50d's `witCopyRelay`; the executed
misses of the plain `Src` transport are this case, see the file header); with `ge` (track O50k), or the edge
`X → jo` is a COPY guard as an edge (`GuardEdge`). -/
theorem joined_side {one cp : Bool} (hcp : cp = true) {k L X s v : Nat} {bX : Blob} {jo : Jmp} {lo : List Nat}
    (hO : OnlyPred bl (ExN bl one cp ge (k + 1)) L X) (hRX : Reach bl X) (hbX : HoonMap.get bl X = some bX)
    (hT : TestSide false s v L bX.fin) (hjo : jo ∈ getJmps bX.fin) (hne : jo.there ≠ L)
    (hlo : SskChain bl jo.there lo L) :
    KidAt bl (ExN bl one cp ge k) one false cp X ∨ Src bl (ExN bl one cp ge k) one false cp X s v ∨
      (KidAt bl (ExN bl one cp ge k) one false cp jo.there ∧ (∃ c w, TestSide true c w jo.there bX.fin) ∧
        ∃ K, KidCopy bl (ExN bl one cp ge k) one false cp K jo.there) ∨
      (ge = true ∧ GuardEdge bl (ExN bl one cp ge k) one cp X jo.there) := by
  by_cases hx : ExN bl one cp ge (k + 1) X jo.there
  · rcases hx with h | ⟨bP, r, d, -, hb, hT2, hs⟩ | hG
    · exact Or.inl h
    rotate_left
    · exact Or.inr (Or.inr (Or.inr hG))
    · rw [hbX] at hb
      cases hb
      have e1 := kr_side_reg hT hT2
      have e2 := testSide_other hT hT2 hne
      subst e1
      have e3 : 1 - d = v := by omega
      rw [e3] at hs
      exact Or.inr (Or.inl hs)
  · have hRj : Reach bl jo.there := Reach.jump hRX hbX hjo
    by_cases hK : KidAt bl (ExN bl one cp ge k) one false cp jo.there
    · rcases kidAt_edge_back hcp hRX hbX hjo rfl (fun h => hx (exN_succ k _ _ h)) hK with
        h | ⟨s', v', hT2, hs⟩ | ⟨hT2, hc⟩
      · exact Or.inl h
      · have e1 := kr_side_reg hT hT2
        have e2 := testSide_other hT hT2 hne
        have hv' := kr_src_le hs
        subst e1
        have e3 : v' = v := by omega
        rw [e3] at hs
        exact Or.inr (Or.inl hs)
      · exact Or.inr (Or.inr (Or.inl ⟨hK, hT2, hc⟩))
    · exfalso
      cases lo with
      | nil => exact hne (sskChain_nil hlo rfl)
      | cons y lo0 =>
        obtain ⟨by', t, hby, hft, hty, hc0⟩ := sskChain_last hlo
        have hRy : Reach bl y := ssk_chain_reach hc0 hRj
        have hk := chain_kept (k := k) hlo hRj hK [X] (keptPath_cons.mpr ⟨hx, trivial⟩)
        rw [List.cons_append] at hk
        have e := hO y by' t hRy hby (by rw [hft]; simp [getJmps]) hty (keptPath_cons.mp hk).1
        subst e
        rw [hbX] at hby
        cases hby
        rw [hft] at hT
        simp [TestSide] at hT

end mid

#check @sskChain_of_not_byp
#check @keptPath_into
#check @mid_behind
#check @mid_behind_meet
#check @mid_mov
#check @mid_meet_direct
#check @testSide_other
#check @joined_side

end Opt
end SkaModel
end Formalization
