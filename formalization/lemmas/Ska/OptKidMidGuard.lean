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
part `mid_src` and `MidSrcCopy` give, with their own residuals), the kid `K` and the join `J` not bypassable, and
`K`'s predecessor's test not joined by the pass.  The structure (the kept domination of `K`, `K`'s one kept
predecessor, its test side, the domination of `J`) goes over by the key step at the guard's level (`mid_keptDom`,
`mid_onlyPred`, `mid_test`, `mid_dom`).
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

/-- **The COPY guard as an edge goes over** (track O50m; aim 1 of O50l 7.1): the COPY core of a guard before at
level `k` (the kid `K`, its one kept predecessor `q` whose test has `K` on its side `s = 1 - v`, the join `J ≠ 0`
dominating `q` with `s` its parameter `kp`) gives a `GuardEdge` after at every test `T` that a kept path reaches
after, kept-dominated by `K` and dominated by `J` before, whose end after tests `r` with `B` on its side `d`, when the
core's knowledge holds after (`hval`, `hsig`: the value edges into `J` and the `~` knower); so `T → B` is excluded
by the union after (or `T` has a kid there).  Hypotheses of the pass: `K` and `J` are not bypassable, and no other
side of `q` chains to `K` (else the pass joins `q`'s sides at `K`). -/
theorem mid_guardEdge (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) (ha : Acyclic bl') {cp ge : Bool}
    (hge : ge = true) {k : Nat}
    (hkey : MidKey bl bl' (ExN bl true cp ge k) (ExU bl' true cp ge) (KidAt bl' (ExU bl' true cp ge) true false cp))
    {K q s v J kp : Nat} {bq bJ : Blob} (hJ0 : J ≠ 0) (hRq : Reach bl q) (hbq : HoonMap.get bl q = some bq)
    (hO : OnlyPred bl (ExN bl true cp ge k) K q) (hcut : TestSide true s (1 - v) K bq.fin) (hdJ : Dom bl J q)
    (hbJ : HoonMap.get bl J = some bJ) (hkp : bJ.par[kp]? = some s)
    (hKb : ¬ SskByp bl K) (hJb : ¬ SskByp bl J)
    (hnj : ∀ jo ∈ getJmps bq.fin, jo.there ≠ K → ∀ lo, ¬ SskChain bl jo.there lo K)
    {T B r d : Nat} {bT' : Blob} (hT : ∃ π, BPath bl' (T :: π) ∧ KeptPath (ExU bl' true cp ge) (T :: π))
    (hbT : HoonMap.get bl' T = some bT') (hTs : TestSide true r d B bT'.fin)
    (hKT : KeptDom bl (ExN bl true cp ge k) K T) (hJT : Dom bl J T)
    (hval : ∀ E u, EdgeIn bl' J kp E (some u) → ¬ ExU bl' true cp ge E J →
      Src bl' (ExU bl' true cp ge) true false cp E u v)
    (hsig : Knows bl' (ExU bl' true cp ge) true false cp
      (fun E => EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J) r (1 - d)) :
    ExU bl' true cp ge T B := by
  have hdE : ∀ Y Z, KidAt bl' (ExU bl' true cp ge) true false cp Y → ExU bl' true cp ge Y Z :=
    fun _ _ h => exU_kid h
  by_cases hdT : KidAt bl' (ExU bl' true cp ge) true false cp T
  · exact exU_kid hdT
  have hKT' : KeptDom bl' (ExU bl' true cp ge) K T := mid_keptDom hM hdE hkey hKT hKb hdT
  by_cases hdK : KidAt bl' (ExU bl' true cp ge) true false cp K
  · exact absurd (kidAt_dom hdK hKT') hdT
  -- `K` is not the entry: `q → K` with `q` reachable, acyclic before
  have hK0 : K ≠ 0 := by
    rintro rfl
    obtain ⟨ρ, hρ⟩ := hA
    obtain ⟨⟨j, hj, hjK⟩, -⟩ := kg_side_jmp hcut
    have h1 := hρ q bq j hbq hj
    rw [hjK] at h1
    exact absurd (kc_rank_reach hρ hRq) (by omega)
  have hnk : ∀ P Y, Reach bl' P → (¬ ∃ π, BPath bl' (P :: π) ∧ KeptPath (ExU bl' true cp ge) (P :: π)) →
      ExU bl' true cp ge P Y := fun P Y hR hn => exU_of_noKept ha hR hn
  have hqh : ∀ bX t, HoonMap.get bl q = some bX → bX.fin ≠ Termin.hop t := by
    intro bX t hb e
    rw [hbq] at hb; cases hb
    rw [e] at hcut; simp [TestSide] at hcut
  have hO' : OnlyPred bl' (ExU bl' true cp ge) K q := mid_onlyPred hM hkey hnk hO hqh hdK
  have hRq' : Reach bl' q := keptDom_pred_reach hK0 hT hKT' hO'
  obtain ⟨-, hq⟩ := hM q
  obtain ⟨fq, hfq, hbq'⟩ := hq bq hbq
  obtain ⟨-, hJ⟩ := hM J
  obtain ⟨fJ, -, hbJ'⟩ := hJ bJ hbJ
  obtain ⟨L', lL, hlL, hT' | ⟨jo, hjo, hne, lo, hlo⟩⟩ := mid_test hfq hcut
  · obtain ⟨-, rfl⟩ := sskChain_of_not_byp hlL hKb
    have hRT : Reach bl' T := by
      obtain ⟨π, hπ, -⟩ := hT
      exact ssk_bpath_reach hπ T List.mem_cons_self
    exact exU_guard hge ⟨bT', r, d, K, q, { bq with fin := fq }, s, v, J, { bJ with fin := fJ }, kp, hRT, hbT, hTs,
      hKT', hJ0, hRq', hbq', hO', hT', mid_dom hM hdJ hJb, mid_dom hM hJT hJb, hbJ', hkp, hval, hsig⟩
  · obtain ⟨-, rfl⟩ := sskChain_of_not_byp hlL hKb
    exact absurd hlo (hnj jo hjo hne lo)

end mid

#check @exU_guard
#check @keptDom_pred_reach
#check @mid_guardEdge

end Opt
end SkaModel
end Formalization
