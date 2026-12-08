import lemmas.Ska.OptKidMidSrcRank

/-!
# The COPY guard as an edge through `+remove-empty-middle` (track O50m)

O50l's `mid_src` returns, as one alternative, the JOINED residual `MidJoined`: the pass joins both sides of a test
`X` at `L`, and `+alias` loses the side's fact below `L`.  At `ge` its executed case is the fourth of
`joined_side`: the edge `X → jo.there` into the relay is a COPY guard as an edge (`GuardEdge`).  Its CONSUMERS (a
test `T` below `L` of the guarded register, with a block `B` on the guarded side) are excluded after by the SAME
guard: the COPY kid `K` and its join `J` are not touched by the pass, so `T → B` is a `GuardEdge` after
(`mid_guardEdge`), and the union after excludes it (`exU_guard`).

Executed first (`scratch-2026-12-09/track-o50m/M.lean`, mode `jgStep`): at every residual of this form (a refining
side `(s0, L, v0)` of `X`, `X → jo.there` a guard edge at some level before, `X`'s jumps all at `L` after), every `T`
reachable after and dominated by `L` after whose end tests `s0` with `B` on its side `1 - v0` has `T → B` a guard
edge after (counts in the README row of this file).

`mid_guardEdge` takes, as hypotheses: the knowledge of the COPY core after (its value edges and its `~` knower, the
part `mid_src` and `MidSrcCopy` give, with their own residuals) and the join `J` not bypassable.  The structure (the
kept domination of the kid, `q` its one kept predecessor, its test side, the domination of `J`) goes over by the key
step at the guard's level (`mid_keptDom`, `mid_onlyPred`, `mid_test`, `mid_dom`), with the kid after the END `M` of
the kid `K`'s chain of relays (track O50q: `mid_chainEnd_only`, `chainEnd_keptDom`, `chainEnd_pred`; `M = K` at a kid
that is no relay).  It returns the remainder: `M` a relay, a relay of the chain reachable after, or `q`'s test joined
at `M` (empty at a kid that is no relay when `q`'s test is not joined at it, `guardRem_not`).
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedSectionVars false

/-- **The union is closed under the guard rule** (`ge` on): a COPY guard as an edge over the union is excluded at
some level. -/
theorem exU_guard {bl : Map Blob} {one cp ge : Bool} (hge : ge = true) {P Y : Nat}
    (h : GuardEdge bl (ExU bl one cp ge) one cp P Y) : ExU bl one cp ge P Y := by
  obtain ⟨K, hK⟩ := exN_sup (bl := bl) (one := one) (cp := cp) (ge := ge)
  exact ⟨K + 1, Or.inr (Or.inr ⟨hge, guardEdge_mono (fun P Y hE hx => let ⟨k, hk⟩ := hx; hK P Y hE k hk) id id h⟩)⟩

section mid
variable {fuel : Nat} {bl bl' : Map Blob}

/-- A block on a kept path after that is kept-dominated after by `K`, `K`'s one kept predecessor after being `q`,
and `K` not the entry: `q` is reachable after. -/
theorem keptDom_pred_reach {ex : Nat → Nat → Prop} {K q T : Nat} (hK0 : K ≠ 0)
    (hT : ∃ π, BPath bl' (T :: π) ∧ KeptPath ex (T :: π)) (hKT : KeptDom bl' ex K T) (hO : OnlyPred bl' ex K q) :
    Reach bl' q := by
  obtain ⟨π, hπ, hk⟩ := hT
  obtain ⟨π', hπ', hk'⟩ := keptPath_at hπ hk K (hKT π hπ hk)
  cases hπ' with
  | start => exact absurd rfl hK0
  | @step p o b j hp hb hj =>
    have hRo : Reach bl' o := ssk_bpath_reach hp o List.mem_cons_self
    rw [onlyPred_kept hO hRo hb hj rfl (keptPath_cons.mp hk').1]
    exact hRo

/-- **`q` is the one kept predecessor after of its kid's chain end** (track O50q; O50p 7.1): the kid `K` (its one
kept predecessor before `q`, no relay) kept-dominates before a block `T` that a kept path reaches after without a kid
there, and `+remove-empty-middle` rewrites `q`'s jump along `K`'s chain `lK` to its end `M`, with no kid after at `M`
and no relay of `lK` reachable after.  An empty chain is `mid_onlyPred`.  Otherwise `K` kept-dominates `M` before
(`chainEnd_keptDom`, through `T`'s lifted kept path, which passes `M`: `sskChain_keptDom`), and a kept after-edge
`p → M` lifts to a kept segment from `p` (`MidKey`) after a kept path to `p` (`mid_keptLift`), so `p` is `q` or a
relay of `lK` (`chainEnd_pred`), which is unreachable after. -/
theorem mid_chainEnd_only (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) (ha : Acyclic bl') {ex : Nat → Nat → Prop}
    {cp ge : Bool} (hkey : MidKey bl bl' ex (ExU bl' true cp ge) (KidAt bl' (ExU bl' true cp ge) true false cp))
    {K q M T : Nat} {lK : List Nat} (hc : SskChain bl K lK M) (hO : OnlyPred bl ex K q)
    (hq : ∀ bq t, HoonMap.get bl q = some bq → bq.fin ≠ Termin.hop t) (hKT : KeptDom bl ex K T)
    (hT : ∃ π, BPath bl' (T :: π) ∧ KeptPath (ExU bl' true cp ge) (T :: π))
    (hdT : ¬ KidAt bl' (ExU bl' true cp ge) true false cp T) (hdM : ¬ KidAt bl' (ExU bl' true cp ge) true false cp M)
    (hun : ∀ y ∈ lK, ¬ Reach bl' y) : OnlyPred bl' (ExU bl' true cp ge) M q := by
  have hdE : ∀ Y Z, KidAt bl' (ExU bl' true cp ge) true false cp Y → ExU bl' true cp ge Y Z :=
    fun _ _ h => exU_kid h
  have hnk : ∀ P Y, Reach bl' P → (¬ ∃ π, BPath bl' (P :: π) ∧ KeptPath (ExU bl' true cp ge) (P :: π)) →
      ExU bl' true cp ge P Y := fun P Y hR hn => exU_of_noKept ha hR hn
  by_cases hl : lK = []
  · have e := sskChain_nil hc hl
    subst e
    exact mid_onlyPred hM hkey hnk hO hq hdM
  obtain ⟨π, hπ, hkπ⟩ := hT
  have hRT : Reach bl' T := ssk_bpath_reach hπ T List.mem_cons_self
  obtain ⟨τ, hτ, hkτ, -⟩ := mid_keptLift hM hdE hkey hπ T π rfl hkπ hdT
  have hMT : M ∈ T :: τ := sskChain_keptDom hc (fun h => hun T h hRT) hKT τ hτ hkτ
  have hd : KeptDom bl ex K M := chainEnd_keptDom hA hc hl hKT hτ hkτ hMT
  intro p b' j' hRp hb hj he hn
  have hk' : ∃ π, BPath bl' (p :: π) ∧ KeptPath (ExU bl' true cp ge) (p :: π) :=
    Classical.byContradiction fun h' => hn (hnk p M hRp h')
  obtain ⟨bP, j, l, hbP, hj0, hl', hkl⟩ := hkey p b' j' hk' hb hj (he ▸ hn) (he ▸ hdM)
  rw [he] at hl' hkl
  obtain ⟨π', hπ', hkπ'⟩ := hk'
  obtain ⟨σ, hσ, hkσ, -⟩ := mid_keptLift hM hdE hkey hπ' p π' rfl hkπ' fun h => hn (exU_kid h)
  rcases chainEnd_pred hA hc hl hd hO hq hσ hkσ hbP hj0 hl' hkl with e | hpl
  · exact e
  · exact absurd hRp (hun p hpl)

/-- **The remainder of `mid_guardEdge` is empty at a kid that is no relay** (track O50q) when no other side of `q`
chains to `K` (`MidCorePass`'s clause): the chain out of `K` is empty. -/
theorem guardRem_not {K M : Nat} {lK : List Nat} {f : Termin} (hKb : ¬ SskByp bl K) (hlK : SskChain bl K lK M)
    (hnj : ∀ jo ∈ getJmps f, jo.there ≠ K → ∀ lo, ¬ SskChain bl jo.there lo K) :
    ¬ (SskByp bl M ∨ ((∃ y ∈ lK, Reach bl' y) ∧ ¬ (NoLti bl ∧ Compiler.ArityOK bl)) ∨
      ∃ jo ∈ getJmps f, jo.there ≠ K ∧ ∃ lo, SskChain bl jo.there lo M) := by
  obtain ⟨rfl, rfl⟩ := sskChain_of_not_byp hlK hKb
  rintro (h | ⟨⟨y, hy, -⟩, -⟩ | ⟨jo, hjo, hne, lo, hlo⟩)
  · exact hKb h
  · exact absurd hy List.not_mem_nil
  · exact hnj jo hjo hne lo hlo

/-- **The COPY guard as an edge goes over** (track O50m; aim 1 of O50l 7.1; track O50q: at the kid's chain end): the
COPY core of a guard before at level `k` (the kid `K`, its one kept predecessor `q` whose test has `K` on its side
`s = 1 - v`, the join `J ≠ 0` dominating `q` with `s` its parameter `kp`) gives a `GuardEdge` after at every test `T`
that a kept path reaches after, kept-dominated by `K` and dominated by `J` before, whose end after tests `r` with `B`
on its side `d`, when the core's knowledge holds after (`hval`, `hsig`: the value edges into `J` and, if a `~` edge
into `J` is kept after, the `~` knower); so `T → B` is excluded by the union after (or `T` has a kid there; with no
kept `~` edge after, the kid after is a COPY kid, track O50n).  The kid after is the end `M` of `K`'s chain `lK`, `q`'s
side after (`mid_test_rw`, `rj_clean`; `M = K` at a kid that is no relay): `M` kept-dominates `T`
(`sskChain_keptDom`, `mid_keptDom`) and `q` is its one kept predecessor after (`mid_chainEnd_only`); the relays of
`lK` are clean, so unreachable after under `NoLti` and the arity (`clean_unreach`).  Hypothesis of the pass: `J` is
not bypassable.  The REMAINDER (returned): `M` is a relay, or a relay of `lK` is reachable after at a map without
`NoLti` or without the arity, or another side of `q` chains to `M` (the pass joins `q`'s sides at `M`); empty at a kid
that is no relay when no other side of `q` chains to it (`guardRem_not`). -/
theorem mid_guardEdge (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) (ha : Acyclic bl') {cp ge : Bool}
    (hge : ge = true) {k : Nat}
    (hkey : MidKey bl bl' (ExN bl true cp ge k) (ExU bl' true cp ge) (KidAt bl' (ExU bl' true cp ge) true false cp))
    {K q s v J kp : Nat} {bq bJ : Blob} (hJ0 : J ≠ 0) (hRq : Reach bl q) (hbq : HoonMap.get bl q = some bq)
    (hO : OnlyPred bl (ExN bl true cp ge k) K q) (hcut : TestSide true s (1 - v) K bq.fin) (hdJ : Dom bl J q)
    (hbJ : HoonMap.get bl J = some bJ) (hkp : bJ.par[kp]? = some s) (hJb : ¬ SskByp bl J)
    {T B r d : Nat} {bT' : Blob} (hT : ∃ π, BPath bl' (T :: π) ∧ KeptPath (ExU bl' true cp ge) (T :: π))
    (hbT : HoonMap.get bl' T = some bT') (hTs : TestSide true r d B bT'.fin)
    (hKT : KeptDom bl (ExN bl true cp ge k) K T) (hJT : Dom bl J T)
    (hval : ∀ E u, EdgeIn bl' J kp E (some u) → ¬ ExU bl' true cp ge E J →
      Src bl' (ExU bl' true cp ge) true false cp E u v)
    (hsig : (∃ E, EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J) → Knows bl' (ExU bl' true cp ge) true false cp
      (fun E => EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J) r (1 - d)) :
    ExU bl' true cp ge T B ∨ ∃ bq' M lK, HoonMap.get bl' q = some bq' ∧ SskChain bl K lK M ∧
      (TestSide true s (1 - v) M bq'.fin ∨ ∃ jo ∈ getJmps bq.fin, jo.there ≠ K ∧ ∃ lo, SskChain bl jo.there lo M) ∧
      (SskByp bl M ∨ ((∃ y ∈ lK, Reach bl' y) ∧ ¬ (NoLti bl ∧ Compiler.ArityOK bl)) ∨
        ∃ jo ∈ getJmps bq.fin, jo.there ≠ K ∧ ∃ lo, SskChain bl jo.there lo M) := by
  have hdE : ∀ Y Z, KidAt bl' (ExU bl' true cp ge) true false cp Y → ExU bl' true cp ge Y Z :=
    fun _ _ h => exU_kid h
  by_cases hdT : KidAt bl' (ExU bl' true cp ge) true false cp T
  · exact Or.inl (exU_kid hdT)
  have hqh : ∀ bX t, HoonMap.get bl q = some bX → bX.fin ≠ Termin.hop t := by
    intro bX t hb e
    rw [hbq] at hb; cases hb
    rw [e] at hcut; simp [TestSide] at hcut
  obtain ⟨-, hq⟩ := hM q
  obtain ⟨fq, hfq, hbq'⟩ := hq bq hbq
  obtain ⟨j, j', hj, hjK, hrw, hTM⟩ := mid_test_rw hfq hcut
  obtain ⟨lK, hlK0, hcl⟩ := rj_clean fuel j j' hrw
  have hlK : SskChain bl K lK j'.there := hjK ▸ hlK0
  generalize j'.there = M at hlK hTM hlK0
  by_cases hrem : SskByp bl M ∨ ((∃ y ∈ lK, Reach bl' y) ∧ ¬ (NoLti bl ∧ Compiler.ArityOK bl)) ∨
      ∃ jo ∈ getJmps bq.fin, jo.there ≠ K ∧ ∃ lo, SskChain bl jo.there lo M
  · exact Or.inr ⟨_, M, lK, hbq', hlK, hTM, hrem⟩
  left
  have hMb : ¬ SskByp bl M := fun h => hrem (Or.inl h)
  -- the chain's relays are clean (`rj_clean`), so unreachable after under `NoLti` and the arity (`clean_unreach`)
  have hun : ∀ y ∈ lK, ¬ Reach bl' y := fun y hy hr => by
    by_cases hNA : NoLti bl ∧ Compiler.ArityOK bl
    · exact clean_unreach hM hNA.1 hNA.2 (hcl y hy) (chain_mem_ne_zero hA hRq hbq hj hlK0 y hy) hr
    · exact hrem (Or.inr (Or.inl ⟨⟨y, hy, hr⟩, hNA⟩))
  have hT' : TestSide true s (1 - v) M fq := hTM.resolve_right fun h => hrem (Or.inr (Or.inr h))
  have hRT : Reach bl' T := by
    obtain ⟨π, hπ, -⟩ := hT
    exact ssk_bpath_reach hπ T List.mem_cons_self
  have hKT' : KeptDom bl' (ExU bl' true cp ge) M T :=
    mid_keptDom hM hdE hkey (sskChain_keptDom hlK (fun h => hun T h hRT) hKT) hMb hdT
  have hdM : ¬ KidAt bl' (ExU bl' true cp ge) true false cp M := fun h => hdT (kidAt_dom h hKT')
  -- `M` is not the entry: `q → K … M` with `q` reachable, acyclic before
  have hM0 : M ≠ 0 := by
    intro e
    obtain ⟨ρ, hρ⟩ := hA
    obtain ⟨⟨j, hj, hjK⟩, -⟩ := kg_side_jmp hcut
    have h1 := hρ q bq j hbq hj
    rw [hjK] at h1
    have h2 := (sskChain_rank hρ hlK).1
    rw [e] at h2
    exact absurd (kc_rank_reach hρ hRq) (by omega)
  have hO' : OnlyPred bl' (ExU bl' true cp ge) M q := mid_chainEnd_only hM hA ha hkey hlK hO hqh hKT hT hdT hdM hun
  have hRq' : Reach bl' q := keptDom_pred_reach hM0 hT hKT' hO'
  obtain ⟨-, hJ⟩ := hM J
  obtain ⟨fJ, -, hbJ'⟩ := hJ bJ hbJ
  by_cases hs : ∃ E, EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J
  · exact exU_guard hge ⟨bT', r, d, M, q, { bq with fin := fq }, s, v, J, { bJ with fin := fJ }, kp, hRT, hbT, hTs,
      hKT', hJ0, hRq', hbq', hO', hT', mid_dom hM hdJ hJb, mid_dom hM hJT hJb, hbJ', hkp, hval, hsig hs⟩
  -- no kept `~` edge into `J` after: `M` is a COPY kid after (`KidCopy`'s first case), and `T` is dead
  · exact exU_kid ⟨M, hKT', Or.inr (Or.inl ⟨q, { bq with fin := fq }, s, v, J, { bJ with fin := fJ }, kp, hJ0, hRq',
      hbq', hO', hT', mid_dom hM hdJ hJb, hbJ', hkp, hval,
      Or.inl fun E hE => Classical.byContradiction fun hx => hs ⟨E, hE, hx⟩⟩)⟩

/-- **The consumers of the JOINED residual's guard case** (track O50m; O50l 7.1): when the edge `X → jo.there` into
the relay is a COPY guard as an edge at level `k0` (the fourth case of `joined_side`, `MidJoined`'s second
disjunct), the guard's COPY core (the kid `K`, its one kept predecessor `q`, the join `J`) excludes, after the pass,
every test `T` below `L` (kept-dominated by `L` before, at a level `k' ≥ k0 + 1` of the key step) of the side's register
`s0` with `B` on its side `1 - v0`, given the core's knowledge after and `mid_guardEdge`'s conditions of the pass.
The guarded register is `s0` and its side is `1 - v0` (`kr_side_reg`, `testSide_other`). -/
theorem midJoined_guard_cons (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) (ha : Acyclic bl') {cp ge : Bool}
    (hge : ge = true) {k0 k' : Nat} (hk' : k0 + 1 ≤ k')
    (hkey : MidKey bl bl' (ExN bl true cp ge k') (ExU bl' true cp ge) (KidAt bl' (ExU bl' true cp ge) true false cp))
    {L X s0 v0 : Nat} {bX : Blob} {jo : Jmp} (hL0 : L ≠ 0) (hO : OnlyPred bl (ExN bl true cp ge (k0 + 1)) L X)
    (hbX : HoonMap.get bl X = some bX) (hTX : TestSide false s0 v0 L bX.fin) (hne : jo.there ≠ L)
    (hG : GuardEdge bl (ExN bl true cp ge k0) true cp X jo.there) :
    ∃ K q bq s v J bJ kp, J ≠ 0 ∧ Reach bl q ∧ HoonMap.get bl q = some bq ∧
      OnlyPred bl (ExN bl true cp ge k0) K q ∧ TestSide true s (1 - v) K bq.fin ∧ Dom bl J q ∧
      HoonMap.get bl J = some bJ ∧ bJ.par[kp]? = some s ∧ KeptDom bl (ExN bl true cp ge k0) K X ∧
      ∀ T B bT', (∃ π, BPath bl' (T :: π) ∧ KeptPath (ExU bl' true cp ge) (T :: π)) → HoonMap.get bl' T = some bT' →
        TestSide true s0 (1 - v0) B bT'.fin → KeptDom bl (ExN bl true cp ge k') L T → Dom bl J T →
        ¬ SskByp bl K → ¬ SskByp bl J → (∀ jo ∈ getJmps bq.fin, jo.there ≠ K → ∀ lo, ¬ SskChain bl jo.there lo K) →
        (∀ E u, EdgeIn bl' J kp E (some u) → ¬ ExU bl' true cp ge E J →
          Src bl' (ExU bl' true cp ge) true false cp E u v) →
        ((∃ E, EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J) → Knows bl' (ExU bl' true cp ge) true false cp
          (fun E => EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J) s0 v0) →
        ExU bl' true cp ge T B := by
  obtain ⟨bP, r, d, K, q, bq, s, v, J, bJ, kp, -, hbP, hT, hdK, hJ0, hRq, hbq, hOq, hcut, hdJ, -, hbJ, hkp, -, -⟩ := hG
  rw [hbX] at hbP
  cases hbP
  have e1 : s0 = r := kr_side_reg hTX hT
  have e2 := testSide_other hTX hT hne
  subst e1
  have e3 : d = 1 - v0 := by omega
  subst e3
  refine ⟨K, q, bq, s, v, J, bJ, kp, hJ0, hRq, hbq, hOq, hcut, hdJ, hbJ, hkp, hdK,
    fun T B bT' hTk hbT hTs hLT hJT hKb hJb hnj hval hsig => ?_⟩
  have le0 : k0 ≤ k' := by omega
  have hKX : KeptDom bl (ExN bl true cp ge k') K X := keptDom_mono (fun _ _ _ h => kc_exN_le le0 h) hdK
  have hXL : KeptDom bl (ExN bl true cp ge k') X L :=
    keptDom_mono (fun _ _ _ h => kc_exN_le hk' h) (keptDom_of_only hO hL0)
  have hOq' : OnlyPred bl (ExN bl true cp ge k') K q := onlyPred_mono (fun _ _ _ h => kc_exN_le le0 h) hOq
  have hsig' : (∃ E, EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J) → Knows bl' (ExU bl' true cp ge) true false cp
      (fun E => EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J) s0 (1 - (1 - v0)) := fun hE => by
    have hv : v0 ≤ 1 := by omega
    rw [show 1 - (1 - v0) = v0 by omega]
    exact hsig hE
  rcases mid_guardEdge hM hA ha hge hkey hJ0 hRq hbq hOq' hcut hdJ hbJ hkp hJb hTk hbT hTs
    (keptDom_trans hKX (keptDom_trans hXL hLT)) hJT hval hsig' with h | ⟨-, M, lK, -, hlK, -, hrem⟩
  · exact h
  · exact absurd hrem (guardRem_not hKb hlK hnj)

end mid

#check @midJoined_guard_cons
#check @exU_guard
#check @keptDom_pred_reach
#check @mid_guardEdge
#check @mid_chainEnd_only
#check @guardRem_not

end Opt
end SkaModel
end Formalization
