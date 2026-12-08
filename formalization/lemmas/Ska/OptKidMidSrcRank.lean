import lemmas.Ska.OptKidMidSrc
import lemmas.Compiler.OptLinkFuel

/-!
# `mid_src`: the `Src` transport through `+remove-empty-middle` by strong induction on rank (track O50l)

O50i proved the cases of the transport at dominators the pass does not bypass (`OptKidMidSrc.lean`).  This file ties
them into ONE theorem, `mid_src`, in the meet mode `one = true` with COPY decisions on, at any `ge`:

* the outer induction is strong induction on the rank `ρ 0 - ρ q` (`mid_src_n`): `mid_behind`'s JOINED case, in
  `joined_side`'s second case, asks the fact AFTER at the test block `X`, which is no sub-derivation but lies above
  `q` (`X` is a predecessor of `L`, which dominates `q`);
* the inner induction is on the `Src` derivation (`%mov`, the meet);
* the conclusion is `MidRes`: `Src` after, or a kid after, or the JOINED residual `MidJoined` (O50i's executed misses:
  the pass joins both sides of a test at `L`, and `+alias` loses the side's fact there; `q` is not dead after).  The
  residual is `joined_side`'s third case (a COPY kid guarded at the relay) or its fourth (`ge = true`: the edge into
  the relay is a COPY guard as an edge, `GuardEdge`; the smallest executed miss, O50i 0.2, is this case at `ge`).

OPEN, as named premises (kind SIMULATION LEMMA each): `MidSrcByp` (the dominators the pass bypasses, O50i 3.2; track
O50r: the meet only) and `MidSrcCopy` (`Src.copy` through the pass, O50i 3.3); and (track O50r) the STRUCTURAL FACT
`MidRelayStop` (a relay the rewrite of a test side stops at dominates no other block), with `NoLti` and the arity.  The levels below are given: the key step at every level up to
`m` (`MidKey`) and the kid transport below `m` (`hKT`; it in turn asks `mid_src` one level lower, so a level
induction ties them, O50h's `midKey_ExU_open`).
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedSectionVars false

/-- A block on a kept path has a kept path of its own (the path's suffix from it). -/
theorem keptPath_at {bl : Map Blob} {ex : Nat → Nat → Prop} : ∀ {l : List Nat}, BPath bl l → KeptPath ex l →
    ∀ D ∈ l, ∃ π, BPath bl (D :: π) ∧ KeptPath ex (D :: π)
  | _, BPath.start, _, D, hD => by
    rw [List.mem_singleton.mp hD]
    exact ⟨[], BPath.start, trivial⟩
  | _, @BPath.step _ _ _ p o b j hp hb hj, hk, D, hD => by
    rcases List.mem_cons.mp hD with rfl | hD
    · exact ⟨o :: p, BPath.step hp hb hj, hk⟩
    · exact keptPath_at hp (keptPath_cons.mp hk).2 D hD

/-- The one kept predecessor of a block other than the entry kept-dominates it. -/
theorem keptDom_of_only {bl : Map Blob} {ex : Nat → Nat → Prop} {L X : Nat} (hO : OnlyPred bl ex L X)
    (hL0 : L ≠ 0) : KeptDom bl ex X L := by
  intro π hπ hk
  cases hπ with
  | start => exact absurd rfl hL0
  | @step p o b j hp hb hj =>
    have hR : Reach bl o := ssk_bpath_reach hp o List.mem_cons_self
    rw [hO o b j hR hb hj rfl (keptPath_cons.mp hk).1]
    exact List.mem_cons_of_mem _ List.mem_cons_self

/-- **`s` is `s0` copied through `%mov`s** (track O50o): `s = s0`, or a reachable block moves `u` into `s`, and `u`
is `s0` copied so (the `Src.mov` steps of `mid_src` between the lost fact and the block that asks it). -/
inductive MovReg (bl : Map Blob) : Nat → Nat → Prop
  | refl (s : Nat) : MovReg bl s s
  | mov {D u s s0 : Nat} {bD : Blob} : Reach bl D → HoonMap.get bl D = some bD → Pole.mov u s ∈ bD.body →
      MovReg bl u s0 → MovReg bl s s0

/-- **The JOINED residual at `q` for the fact `s = v`** (track O50l; O50i's executed misses of the plain transport;
track O50o: the register and the value recorded): `q` is kept-dominated, over the edges of level `m`, by the side `L`
of a test of `s0` at `X` with `L` on its side `s0 = v`, `X` the one kept predecessor of `L` at level `k + 1 ≤ m`,
whose OTHER side `jo` chains to `L` (the pass joins both sides at `L`, and `+alias` loses `s0` there), with a COPY
kid guarded at the relay `jo.there` (`joined_side`'s third case) or, at `ge`, the edge `X → jo.there` a COPY guard as
an edge (its fourth case); and `s` is `s0` copied through `%mov`s (`MovReg`; O50m's FACT mode: every lost fact is on
`s0` itself, 110 of 110). -/
def MidJoined (bl : Map Blob) (one cp ge : Bool) (m q s v : Nat) : Prop :=
  ∃ k L X bX s0 jo lo, k + 1 ≤ m ∧ MovReg bl s s0 ∧ KeptDom bl (ExN bl one cp ge m) L q ∧
    OnlyPred bl (ExN bl one cp ge (k + 1)) L X ∧
    Reach bl X ∧ HoonMap.get bl X = some bX ∧ TestSide false s0 v L bX.fin ∧ jo ∈ getJmps bX.fin ∧
    jo.there ≠ L ∧ SskChain bl jo.there lo L ∧
    ((KidAt bl (ExN bl one cp ge k) one false cp jo.there ∧ (∃ c w, TestSide true c w jo.there bX.fin) ∧
        ∃ K, KidCopy bl (ExN bl one cp ge k) one false cp K jo.there) ∨
      (ge = true ∧ GuardEdge bl (ExN bl one cp ge k) one cp X jo.there))

/-- **What the transport gives at `q`** (meet mode `one = true`; after: the union `ExU bl'`): `q` knows `s = v` after,
or it has a kid after, or the JOINED residual holds at `q` before (level `m`). -/
def MidRes (bl bl' : Map Blob) (cp ge : Bool) (m q s v : Nat) : Prop :=
  Src bl' (ExU bl' true cp ge) true false cp q s v ∨ KidAt bl' (ExU bl' true cp ge) true false cp q ∨
    MidJoined bl true cp ge m q s v

/-- **OPEN (track O50r; O50q 7.2; track O50s: over KEPT domination), kind STRUCTURAL FACT OF THE INPUT: a relay at
which the rewrite of a test side stops kept-dominates no other block.**  At a reachable test `X` whose side `j.there`
is a relay, when `+remove-empty-middle` rewrites `j` to `j'` (`rewrite-jump` stops at a relay only when its `%hop`
has arguments, or at once when `j` has some) and `j'.there` is a relay, no block `q ≠ j'.there` reachable after and
reached before by a kept path of a level `k` is kept-dominated by `j'.there` at that level.  This closes
`MidSrcByp`'s former first clause (`mid_relay_side`, at level `0`: there `j'.there` would dominate `q`,
`sskChain_dom`) and `MidGuardRelay` (`midGuardRelay_of`: the guard core's relay kid kept-dominates `P`, so its
chain's end does).  Track O50s: the kept form is the old one (`¬ Dom`) at level `0` and asks more at the higher
levels.  Executed: `scratch-2026-12-09/track-o50q/Q2.lean` mode `RD` (the full form: the registered corpus's 73
middle steps, 174 relay sides, the rewrite stops at a relay at 101, 0 pairs); `scratch-2026-12-09/track-o50s/R3.lean`
mode `KD` (the kept form at the `ge` levels `0`–`3`, every block `T ≠ M` reachable after and kept-reachable before at
the level): the registered corpus, the 16 entries whose middle steps stop a rewrite at a relay (all 101 stopping
relays, 51,286 candidate triples; entry 549 in 830 s), 0 kept-dominated.  NOT derivable from
`TotInv` and the arity (a fact about real code, as the old form): on O50j's witness steps (`R5.lean` mode `KS`, every
map `TotInv` and arity) the kept form fails on the loop's own middle steps at 1,425 triples at tests the pass does not
join (1,433 with the joined ones; the full form there: 0, and 8 at joined tests), and the raw variants through the pass alone fail both forms
(a relay `%hop` with arguments into a block with one predecessor, which `+remove-hops` would merge).  Track O50t:
PROVED from `RelayLive` (`midRelayStop_of`: the relay's join has another live entry at every level), acyclic, the
test sides passing no arguments. -/
def MidRelayStop (fuel : Nat) (bl bl' : Map Blob) (cp ge : Bool) : Prop :=
  ∀ X bX s v j j' q k, Reach bl X → HoonMap.get bl X = some bX → j ∈ getJmps bX.fin →
    TestSide true s v j.there bX.fin → SskByp bl j.there → rewriteJump bl fuel j = some j' → SskByp bl j'.there →
    q ≠ j'.there → Reach bl' q → (∃ π, BPath bl (q :: π) ∧ KeptPath (ExN bl true cp ge k) (q :: π)) →
    ¬ KeptDom bl (ExN bl true cp ge k) j'.there q

/-- **OPEN (track O50l; O50i 3.2), kind SIMULATION LEMMA: the transport at a dominator the pass bypasses**, at level
`m`: a meet (mode `one = true`) at a bypassable join `J`, or from its one kept predecessor `E0` that is a relay, given
the transport at `E0`.  Executed only as part of the plain transport (O50i 0.2: 0 misses on 11,816 random and 73
corpus middle steps; the 4 misses on witness variants are all the JOINED residual).  History of the former first
clause (`Behind` whose side `L` is bypassable): track O50o proved the chain-end lemma (`sskChain_dom`,
`sskChain_end_pred`); track O50p closed it at a side whose chain end `M` is no relay and whose relays are unreachable
after (`mid_relay_side`); track O50q showed the chain's relays clean (`rj_clean`), so unreachable after under `NoLti`
and the arity (`clean_unreach`), and closed `q = M`; track O50r: `mid_src` takes `NoLti`, the arity and the
STRUCTURAL FACT `MidRelayStop` (a relay `M` the rewrite stops at dominates no other block), so the clause is gone. -/
def MidSrcByp (bl bl' : Map Blob) (cp ge : Bool) (m : Nat) : Prop :=
  ∀ q s v J E0 bE0 j0, (∃ π, BPath bl' (q :: π) ∧ KeptPath (ExU bl' true cp ge) (q :: π)) → J ≠ 0 →
    Dom bl J q → Reach bl E0 → HoonMap.get bl E0 = some bE0 → j0 ∈ getJmps bE0.fin → j0.there = J →
    Src bl (ExN bl true cp ge m) true false cp E0 s v → OnlyPred bl (ExN bl true cp ge m) J E0 →
    (SskByp bl J ∨ SskByp bl E0) →
    ((∃ π, BPath bl' (E0 :: π) ∧ KeptPath (ExU bl' true cp ge) (E0 :: π)) → MidRes bl bl' cp ge m E0 s v) →
    MidRes bl bl' cp ge m q s v

/-- **OPEN (track O50l; O50i 3.3, O50c 7.3), kind SIMULATION LEMMA: `Src.copy` through the pass**, at level `m`,
given the transport at the value sources.  Executed only as part of the plain transport (O50i 0.2). -/
def MidSrcCopy (bl bl' : Map Blob) (cp ge : Bool) (m : Nat) : Prop :=
  ∀ q s v J k E0 u0 bJ, (∃ π, BPath bl' (q :: π) ∧ KeptPath (ExU bl' true cp ge) (q :: π)) → J ≠ 0 →
    Dom bl J q → HoonMap.get bl J = some bJ → bJ.par[k]? = some s →
    (∀ E, EdgeIn bl J k E none → ExN bl true cp ge m E J) → EdgeIn bl J k E0 (some u0) →
    Src bl (ExN bl true cp ge m) true false cp E0 u0 v →
    (∀ E u, EdgeIn bl J k E (some u) → ¬ ExN bl true cp ge m E J → Src bl (ExN bl true cp ge m) true false cp E u v) →
    ((∃ π, BPath bl' (E0 :: π) ∧ KeptPath (ExU bl' true cp ge) (E0 :: π)) → MidRes bl bl' cp ge m E0 u0 v) →
    (∀ E u, EdgeIn bl J k E (some u) → ¬ ExN bl true cp ge m E J →
      (∃ π, BPath bl' (E :: π) ∧ KeptPath (ExU bl' true cp ge) (E :: π)) → MidRes bl bl' cp ge m E u v) →
    MidRes bl bl' cp ge m q s v

/-- The residual goes down a kept domination and up the levels. -/
theorem midJoined_up {bl : Map Blob} {one cp ge : Bool} {j j' x q s v : Nat} (hjj : j ≤ j')
    (h : MidJoined bl one cp ge j x s v) (hd : KeptDom bl (ExN bl one cp ge j') x q) :
    MidJoined bl one cp ge j' q s v := by
  obtain ⟨k, L, X, bX, s0, jo, lo, hkj, hmv, hK, rest⟩ := h
  exact ⟨k, L, X, bX, s0, jo, lo, Nat.le_trans hkj hjj, hmv,
    keptDom_trans (keptDom_mono (fun _ _ _ h => kc_exN_le hjj h) hK) hd, rest⟩

/-- The residual for `u` at the block of a `%mov u s` that dominates `q` is one for `s` at `q`. -/
theorem midJoined_mov {bl : Map Blob} {one cp ge : Bool} {j D q u s v : Nat} {bD : Blob} (hRD : Reach bl D)
    (hbD : HoonMap.get bl D = some bD) (hmv : Pole.mov u s ∈ bD.body) (h : MidJoined bl one cp ge j D u v)
    (hd : KeptDom bl (ExN bl one cp ge j) D q) : MidJoined bl one cp ge j q s v := by
  obtain ⟨k, L, X, bX, s0, jo, lo, hkj, hm, hK, rest⟩ := midJoined_up (Nat.le_refl j) h hd
  exact ⟨k, L, X, bX, s0, jo, lo, hkj, MovReg.mov hRD hbD hmv hm, hK, rest⟩

/-- At level `0` there is no JOINED case: the chain's last relay would be a second kept predecessor of `L`. -/
theorem joined_zero {bl : Map Blob} {one cp ge : Bool} {L X s v : Nat} {bX : Blob} {jo : Jmp} {lo : List Nat}
    (hO : OnlyPred bl (ExN bl one cp ge 0) L X) (hRX : Reach bl X) (hbX : HoonMap.get bl X = some bX)
    (hT : TestSide false s v L bX.fin) (hjo : jo ∈ getJmps bX.fin) (hne : jo.there ≠ L)
    (hlo : SskChain bl jo.there lo L) : False := by
  have hRj : Reach bl jo.there := Reach.jump hRX hbX hjo
  cases lo with
  | nil => exact hne (sskChain_nil hlo rfl)
  | cons y lo0 =>
    obtain ⟨by', t, hby, hft, hty, hc0⟩ := sskChain_last hlo
    have hRy : Reach bl y := ssk_chain_reach hc0 hRj
    have e := hO y by' t hRy hby (by rw [hft]; simp [getJmps]) hty (fun h => h.elim)
    subst e
    rw [hbX] at hby
    cases hby
    rw [hft] at hT
    simp [TestSide] at hT

/-- On a path of blocks, a block before the last has a successor on the path. -/
theorem bpath_succ {bl : Map Blob} : ∀ {l : List Nat}, BPath bl l → ∀ {q : Nat} {p : List Nat}, l = q :: p →
    ∀ x ∈ p, ∃ b j, HoonMap.get bl x = some b ∧ j ∈ getJmps b.fin ∧ j.there ∈ l
  | _, BPath.start, _, _, e, x, hx => by
    simp only [List.cons.injEq] at e
    rw [← e.2] at hx
    cases hx
  | _, @BPath.step _ _ _ p0 o b j hp hb hj, _, _, e, x, hx => by
    simp only [List.cons.injEq] at e
    rw [← e.2] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, j, hb, hj, List.mem_cons_self⟩
    · obtain ⟨b', j', hb', hj', hm⟩ := bpath_succ hp rfl x hx
      exact ⟨b', j', hb', hj', List.mem_cons_of_mem _ hm⟩

/-- The rank drops along a chain of bypassed blocks, strictly when it is not empty. -/
theorem sskChain_rank {bl : Map Blob} {ρ : Nat → Nat}
    (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o) {x m : Nat} {l : List Nat}
    (hc : SskChain bl x l m) : ρ m ≤ ρ x ∧ (l ≠ [] → ρ m < ρ x) := by
  induction hc with
  | refl => exact ⟨Nat.le_refl _, fun h => absurd rfl h⟩
  | @step x bx t l m hx _ ht _ _ ih =>
    have h1 := hρ x bx t hx (by rw [ht]; simp [getJmps])
    have h2 := ih.1
    exact ⟨by omega, fun _ => by omega⟩

/-- **A path through a chain's first block passes its end** (track O50q; the core of `sskChain_dom`): a bypassed
block ends in a `%hop`, so a path through it goes on to its one successor; a path to a block `q` that is no bypassed
block of the chain, through the chain's first block `x`, passes the chain's end `m`. -/
theorem sskChain_mem {bl : Map Blob} {x m : Nat} {l : List Nat} (hc : SskChain bl x l m) {q : Nat} :
    q ∉ l → ∀ {p : List Nat}, BPath bl (q :: p) → x ∈ q :: p → m ∈ q :: p := by
  induction hc with
  | refl => exact fun _ _ _ h => h
  | @step x bx t l m hx _ ht _ _ ih =>
    intro hq p hp hxp
    have hqx : q ≠ x := fun e => hq (by rw [e]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl))
    refine ih (fun h => hq (List.mem_append_left _ h)) hp ?_
    rcases List.mem_cons.mp hxp with e | hxp
    · exact absurd e.symm hqx
    · obtain ⟨b, j, hb, hj, hm⟩ := bpath_succ hp rfl x hxp
      rw [hx] at hb
      cases hb
      rw [ht] at hj
      simp [getJmps] at hj
      subst hj
      exact hm

/-- **The chain end dominates what the chain's first block dominates** (track O50o; O50n 7.4, the chain-end lemma's
first half): a block `q` dominated by `x` that is no bypassed block of the chain is dominated by the chain's end `m`
(`sskChain_mem`). -/
theorem sskChain_dom {bl : Map Blob} {x m : Nat} {l : List Nat} (hc : SskChain bl x l m) {q : Nat} :
    q ∉ l → Dom bl x q → Dom bl m q :=
  fun hq hd p hp => sskChain_mem hc hq hp (hd p hp)

/-- **The chain end kept-dominates what the chain's first block kept-dominates** (track O50q; `sskChain_mem`). -/
theorem sskChain_keptDom {bl : Map Blob} {ex : Nat → Nat → Prop} {x m : Nat} {l : List Nat}
    (hc : SskChain bl x l m) {q : Nat} (hq : q ∉ l) (hd : KeptDom bl ex x q) : KeptDom bl ex m q :=
  fun p hp hk => sskChain_mem hc hq hp (hd p hp hk)

/-- A chain that is not empty holds its first block (track O50q). -/
theorem sskChain_start_mem {bl : Map Blob} {x m : Nat} {l : List Nat} (hc : SskChain bl x l m) (hl : l ≠ []) :
    x ∈ l := by
  cases hc with
  | refl => exact absurd rfl hl
  | step _ _ _ _ _ => exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- **Every reachable predecessor of the chain end is a bypassed block of the chain** (track O50o; O50n 7.4, the
chain-end lemma's second half), when the chain's first block dominates its end, acyclic: a predecessor `p` outside
the chain is dominated by `x` (a path to `p` with the edge `p → m` passes `x`, and `x ≠ m`), hence by `m`
(`sskChain_dom`), and the edge `p → m` then climbs the rank (`kc_dom_rank`). -/
theorem sskChain_end_pred {bl : Map Blob} (hA : Acyclic bl) {x m : Nat} {l : List Nat} (hc : SskChain bl x l m)
    (hl : l ≠ []) (hd : Dom bl x m) {p : Nat} {bp : Blob} {j : Jmp} (hRp : Reach bl p)
    (hbp : HoonMap.get bl p = some bp) (hj : j ∈ getJmps bp.fin) (he : j.there = m) : p ∈ l := by
  obtain ⟨ρ, hρ⟩ := hA
  have hxm : x ≠ m := fun e => by
    have := (sskChain_rank hρ hc).2 hl
    rw [e] at this
    omega
  refine Classical.byContradiction fun hp => ?_
  have hdp : Dom bl x p := fun π hπ => by
    rcases List.mem_cons.mp (hd (p :: π) (he ▸ BPath.step hπ hbp hj)) with e | h
    · exact absurd e hxm
    · exact h
  have h1 := kc_dom_rank hρ (sskChain_dom hc hp hdp) hRp
  have h2 := hρ p bp j hbp hj
  rw [he] at h2
  omega

/-- **Every reachable predecessor of a block of the chain after its first is a bypassed block of the chain**
(track O50p; `sskChain_end_pred` along the chain), when the first block `L` dominates the end, acyclic: `L` then
dominates every block of the chain (a relay's one successor), so `sskChain_end_pred` applies to each prefix. -/
theorem sskChain_pred_mem {bl : Map Blob} (hA : Acyclic bl) {L : Nat} : ∀ {lL : List Nat} {M : Nat},
    SskChain bl L lL M → Dom bl L M → ∀ y ∈ M :: lL, y ≠ L → ∀ z bz jz, Reach bl z → HoonMap.get bl z = some bz →
      jz ∈ getJmps bz.fin → jz.there = y → z ∈ lL
  | [], M, hc, _, y, hy, hyL, _, _, _, _, _, _, _ => by
    have e := sskChain_nil hc rfl
    rw [List.mem_singleton] at hy
    exact absurd (hy.trans e.symm) hyL
  | y0 :: l0, M, hc, hd, y, hy, hyL, z, bz, jz, hRz, hbz, hjz, hez => by
    obtain ⟨by0, t, hby0, hft, hty, hc0⟩ := sskChain_last hc
    rcases List.mem_cons.mp hy with rfl | hy
    · exact sskChain_end_pred hA hc (List.cons_ne_nil _ _) hd hRz hbz hjz hez
    · have hLM : L ≠ M := fun e => by
        obtain ⟨ρ, hρ⟩ := hA
        have := (sskChain_rank hρ hc).2 (List.cons_ne_nil _ _)
        rw [e] at this
        omega
      have hd0 : Dom bl L y0 := fun π hπ => by
        have hp : BPath bl (M :: y0 :: π) := hty ▸ BPath.step hπ hby0 (by rw [hft]; simp [getJmps])
        rcases List.mem_cons.mp (hd _ hp) with e | h
        · exact absurd e hLM
        · exact h
      exact List.mem_cons_of_mem _ (sskChain_pred_mem hA hc0 hd0 y hy hyL z bz jz hRz hbz hjz hez)

/-- **A kept segment into the chain comes from `L`'s one kept predecessor or from the chain** (track O50p): a kept
segment of relays from `p` (its jump to `w`, then the chain `w … y`) that ends in a block `y` of the chain of `L`
(or its end `M`), with `L` dominating `M`: walking back from `y`, every block stays in the chain until `L`, whose
kept predecessor is `X` (no relay, `OnlyPred`); so `p` is `X` or a block of the chain (`sskChain_pred_mem`). -/
theorem relay_seg_pred {bl : Map Blob} (hA : Acyclic bl) {ex : Nat → Nat → Prop} {L X M : Nat} {lL : List Nat}
    (hc : SskChain bl L lL M) (hd : Dom bl L M) (hO : OnlyPred bl ex L X)
    (hX : ∀ bX t, HoonMap.get bl X = some bX → bX.fin ≠ Termin.hop t) {p w : Nat} {bp : Blob} {jp : Jmp}
    (hRp : Reach bl p) (hbp : HoonMap.get bl p = some bp) (hjp : jp ∈ getJmps bp.fin) (hw : jp.there = w) :
    ∀ {l : List Nat} {y : Nat}, SskChain bl w l y → KeptPath ex (y :: (l ++ [p])) → y ∈ M :: lL → p = X ∨ p ∈ lL
  | [], y, hcw, hk, hy => by
    have e := sskChain_nil hcw rfl
    subst e hw
    by_cases hyL : jp.there = L
    · exact Or.inl (hO p bp jp hRp hbp hjp hyL (hyL ▸ (keptPath_cons.mp hk).1))
    · exact Or.inr (sskChain_pred_mem hA hc hd _ hy hyL p bp jp hRp hbp hjp rfl)
  | z :: l0, y, hcw, hk, hy => by
    obtain ⟨bz, t, hbz, hft, hty, hc0⟩ := sskChain_last hcw
    rw [List.cons_append] at hk
    obtain ⟨hn, hk0⟩ := keptPath_cons.mp hk
    have hRz : Reach bl z := ssk_chain_reach hc0 (hw ▸ Reach.jump hRp hbp hjp)
    have htz : t ∈ getJmps bz.fin := by rw [hft]; simp [getJmps]
    by_cases hyL : y = L
    · subst hyL
      have e := hO z bz t hRz hbz htz hty hn
      subst e
      exact absurd hft (hX bz t hbz)
    · exact relay_seg_pred hA hc hd hO hX hRp hbp hjp hw hc0 hk0
        (List.mem_cons_of_mem _ (sskChain_pred_mem hA hc hd y hy hyL z bz t hRz hbz htz hty))

/-- **A chain into `L`'s chain enters it at `L`** (track O50p): a chain of relays from a reachable `a` to a block of
`L`'s chain (or its end `M`), with `L` dominating `M`, starts in the chain, or passes `L` (`sskChain_pred_mem`). -/
theorem sskChain_into {bl : Map Blob} (hA : Acyclic bl) {L M : Nat} {lL : List Nat} (hc : SskChain bl L lL M)
    (hd : Dom bl L M) {a : Nat} {lo : List Nat} {m : Nat} (ho : SskChain bl a lo m) :
    m ∈ M :: lL → Reach bl a → a ∈ M :: lL ∨ ∃ lo1, SskChain bl a lo1 L := by
  induction ho with
  | refl => exact fun hm _ => Or.inl hm
  | @step x bx t l m hx hbd ht hp hc' ih =>
    intro hm hRx
    have htx : t ∈ getJmps bx.fin := by rw [ht]; simp [getJmps]
    rcases ih hm (Reach.jump hRx hx htx) with h | ⟨lo1, h⟩
    · by_cases hL : t.there = L
      · exact Or.inr ⟨[] ++ [x], SskChain.step hx hbd ht hp (hL ▸ SskChain.refl _)⟩
      · exact Or.inl (List.mem_cons_of_mem _ (sskChain_pred_mem hA hc hd _ h hL x bx t hRx hx htx rfl))
    · exact Or.inr ⟨lo1 ++ [x], SskChain.step hx hbd ht hp h⟩

/-- The first edge of a kept segment through a chain is kept (track O50q): in `m :: (l ++ [p])`, the chain `a … m`
after `p`'s jump to `a`, the edge `p → a` is the segment's last. -/
theorem chain_seg_first {bl : Map Blob} {ex : Nat → Nat → Prop} {a p : Nat} :
    ∀ {l : List Nat} {m : Nat}, SskChain bl a l m → KeptPath ex (m :: (l ++ [p])) → ¬ ex p a
  | [], _, hc, hk => by
    have e := sskChain_nil hc rfl
    subst e
    exact (keptPath_cons.mp hk).1
  | _ :: _, _, hc, hk => by
    obtain ⟨-, -, -, -, -, hc0⟩ := sskChain_last hc
    exact chain_seg_first hc0 (keptPath_cons.mp hk).2

/-- **A block of a kept segment's chain is its first block, or a relay of the chain hops into it over a kept edge**
(track O50q). -/
theorem chain_seg_mem {bl : Map Blob} {ex : Nat → Nat → Prop} {a p K : Nat} (hRa : Reach bl a) :
    ∀ {l : List Nat} {m : Nat}, SskChain bl a l m → KeptPath ex (m :: (l ++ [p])) → K ∈ l →
      K = a ∨ ∃ z bz t, Reach bl z ∧ HoonMap.get bl z = some bz ∧ bz.fin = Termin.hop t ∧ t.there = K ∧ ¬ ex z K
  | [], _, _, _, hK => absurd hK List.not_mem_nil
  | y :: l0, _, hc, hk, hK => by
    obtain ⟨-, -, -, -, -, hc0⟩ := sskChain_last hc
    rcases List.mem_cons.mp hK with rfl | hK
    · cases l0 with
      | nil => exact Or.inl (sskChain_nil hc0 rfl).symm
      | cons z l1 =>
        obtain ⟨bz, t, hbz, hft, htz, hc1⟩ := sskChain_last hc0
        exact Or.inr ⟨z, bz, t, ssk_chain_reach hc1 hRa, hbz, hft, htz,
          (keptPath_cons.mp (keptPath_cons.mp hk).2).1⟩
    · exact chain_seg_mem hRa hc0 (keptPath_cons.mp hk).2 hK

/-- A kept path through `M`, its part after `M` replaced by another kept path from `M` (track O50q; `kc_splice`
for `KeptPath`). -/
theorem keptPath_splice {ex : Nat → Nat → Prop} {M : Nat} {post rest : List Nat} (h2 : KeptPath ex (M :: rest)) :
    ∀ pre : List Nat, KeptPath ex (pre ++ M :: post) → KeptPath ex (pre ++ M :: rest)
  | [], _ => h2
  | [_], h => keptPath_cons.mpr ⟨(keptPath_cons.mp h).1, h2⟩
  | _ :: b :: pre, h => keptPath_cons.mpr ⟨(keptPath_cons.mp h).1, keptPath_splice h2 (b :: pre) (keptPath_cons.mp h).2⟩

/-- **A relay kid kept-dominates its chain's end** (track O50q), when it kept-dominates a block `T` with a kept path
through the end `M`: a kept path to `M`, spliced with that path's part after `M`, reaches `T`, so it passes `K`; the
part after `M` and `M` itself rank below `K` (acyclic; the chain is not empty). -/
theorem chainEnd_keptDom {bl : Map Blob} (hA : Acyclic bl) {ex : Nat → Nat → Prop} {K M T : Nat} {lK : List Nat}
    (hc : SskChain bl K lK M) (hl : lK ≠ []) (hKT : KeptDom bl ex K T) {τ : List Nat} (hτ : BPath bl (T :: τ))
    (hkτ : KeptPath ex (T :: τ)) (hM : M ∈ T :: τ) : KeptDom bl ex K M := by
  obtain ⟨ρ, hρ⟩ := hA
  have hMK : ρ M < ρ K := (sskChain_rank hρ hc).2 hl
  intro ν hν hkν
  obtain ⟨pre, post, e⟩ := List.append_of_mem hM
  have hsp : BPath bl (pre ++ M :: ν) := kc_splice hν hτ pre post e
  have hsk : KeptPath ex (pre ++ M :: ν) := keptPath_splice hkν pre (by rw [← e]; exact hkτ)
  have hq : ∃ rest, pre ++ M :: ν = T :: rest := by
    cases pre with
    | nil => simp only [List.nil_append, List.cons.injEq] at e; exact ⟨ν, by simp [e.1]⟩
    | cons c pre => simp only [List.cons_append, List.cons.injEq] at e; exact ⟨pre ++ M :: ν, by simp [e.1]⟩
  obtain ⟨rest, hr⟩ := hq
  have hK := hKT rest (hr ▸ hsp) (hr ▸ hsk)
  rw [← hr] at hK
  rcases List.mem_append.mp hK with h | h
  · exact absurd (kc_path_rank2 hρ hsp pre rfl K h) (Nat.lt_asymm hMK)
  · rcases List.mem_cons.mp h with e' | h
    · exact absurd (e' ▸ hMK) (Nat.lt_irrefl _)
    · exact List.mem_cons_of_mem _ h

/-- **A kept segment into a relay kid's chain end comes from the kid's one kept predecessor or from the chain**
(track O50q; `relay_seg_pred` over the KEPT edges): `p`'s kept segment through the chain `l` to `M`, after a kept
path to `p`, is a kept path to `M`, so it passes `K` (`hd`).  In `l`: the segment enters `K` from `p` or from a relay,
over a kept edge, and `K`'s one kept predecessor `q` is no relay (`chain_seg_mem`).  At `p`: `p` is `K`.  Below
`p`: the path to `p` through `K` passes `M` (`sskChain_mem`), against the ranks. -/
theorem chainEnd_pred {bl : Map Blob} (hA : Acyclic bl) {ex : Nat → Nat → Prop} {K q M : Nat} {lK : List Nat}
    (hc : SskChain bl K lK M) (hl : lK ≠ []) (hd : KeptDom bl ex K M) (hO : OnlyPred bl ex K q)
    (hq : ∀ bq t, HoonMap.get bl q = some bq → bq.fin ≠ Termin.hop t) {p : Nat} {σ : List Nat}
    (hσ : BPath bl (p :: σ)) (hkσ : KeptPath ex (p :: σ)) {bp : Blob} {jp : Jmp} {l : List Nat}
    (hbp : HoonMap.get bl p = some bp) (hjp : jp ∈ getJmps bp.fin) (hlp : SskChain bl jp.there l M)
    (hkl : KeptPath ex (M :: (l ++ [p]))) : p = q ∨ p ∈ lK := by
  have ⟨ρ, hρ⟩ := hA
  have hMK : ρ M < ρ K := (sskChain_rank hρ hc).2 hl
  have hRp : Reach bl p := ssk_bpath_reach hσ p List.mem_cons_self
  have hpM : ρ M < ρ p := Nat.lt_of_le_of_lt (sskChain_rank hρ hlp).1 (hρ p bp jp hbp hjp)
  have hB : BPath bl (M :: (l ++ p :: σ)) := ssk_chain_bpath hlp (p :: σ) (BPath.step hσ hbp hjp)
  have hk : KeptPath ex (M :: (l ++ p :: σ)) := keptPath_app l M hkl hkσ
  rcases List.mem_cons.mp (hd _ hB hk) with e | h
  · exact absurd (e ▸ hMK) (Nat.lt_irrefl _)
  rcases List.mem_append.mp h with h | h
  · rcases chain_seg_mem (Reach.jump hRp hbp hjp) hlp hkl h with e | ⟨z, bz, t, hRz, hbz, hft, htz, hnz⟩
    · refine Or.inl (hO p bp jp hRp hbp hjp e.symm ?_)
      rw [e]
      exact chain_seg_first hlp hkl
    · have e := hO z bz t hRz hbz (by rw [hft]; simp [getJmps]) htz hnz
      subst e
      exact absurd hft (hq bz t hbz)
  rcases List.mem_cons.mp h with e | h
  · exact Or.inr (e ▸ sskChain_start_mem hc hl)
  by_cases hpl : p ∈ lK
  · exact Or.inr hpl
  rcases List.mem_cons.mp (sskChain_mem hc hpl hσ (List.mem_cons_of_mem _ h)) with e | h
  · exact absurd (e ▸ hpM) (Nat.lt_irrefl _)
  · exact absurd (kc_path_rank hρ hσ rfl M h) (Nat.lt_asymm hpM)

/-- **A relay that `rewrite-jump` passes** (track O50q): no parameters, an empty body, a `%hop` without arguments. -/
def CleanRelay (bl : Map Blob) (y : Nat) : Prop :=
  ∃ b t, HoonMap.get bl y = some b ∧ b.par = [] ∧ b.body = [] ∧ b.fin = Termin.hop t ∧ t.args = []

/-- **`rewrite-jump` passes clean relays only** (track O50q; `ssk_rj` with the relays' form). -/
theorem rj_clean {bl : Map Blob} : ∀ (n : Nat) (j j' : Jmp), rewriteJump bl n j = some j' →
    ∃ l, SskChain bl j.there l j'.there ∧ ∀ y ∈ l, CleanRelay bl y
  | 0, _, _, h => by simp [rewriteJump] at h
  | n + 1, j, j', h => by
    simp only [rewriteJump] at h
    split at h
    · cases h; exact ⟨[], SskChain.refl _, fun _ h => absurd h List.not_mem_nil⟩
    · obtain ⟨nex, hn, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
      · rename_i hp
        split at h
        · cases h; exact ⟨[], SskChain.refl _, fun _ h => absurd h List.not_mem_nil⟩
        · rename_i hb
          split at h
          · rename_i t ht
            split at h
            · cases h; exact ⟨[], SskChain.refl _, fun _ h => absurd h List.not_mem_nil⟩
            · rename_i hta
              obtain ⟨l, hl, hcl⟩ := rj_clean n t j' h
              have hp' : nex.par = [] := by simpa using hp
              have hb' : nex.body = [] := by simpa using hb
              have hta' : t.args = [] := by simpa using hta
              refine ⟨l ++ [j.there], SskChain.step hn hb' ht (fun k hk => by rw [hp'] at hk; cases hk) hl,
                fun y hy => ?_⟩
              rcases List.mem_append.mp hy with hy | hy
              · exact hcl y hy
              · rw [List.mem_singleton.mp hy]
                exact ⟨nex, t, hn, hp', hb', ht, hta'⟩
          · cases h; exact ⟨[], SskChain.refl _, fun _ h => absurd h List.not_mem_nil⟩

/-- **`rewrite-jump` stops at a clean relay only when the jump has arguments** (track O50q): then the jump is
unchanged. -/
theorem rj_end_clean {bl : Map Blob} : ∀ (n : Nat) (j j' : Jmp), rewriteJump bl n j = some j' →
    CleanRelay bl j'.there → j' = j ∧ j.args ≠ []
  | 0, _, _, h, _ => by simp [rewriteJump] at h
  | n + 1, j, j', h, hc => by
    simp only [rewriteJump] at h
    split at h
    · rename_i ha
      cases h
      exact ⟨rfl, ha⟩
    · obtain ⟨nex, hn, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
      · split at h
        · rename_i hbd
          cases h
          obtain ⟨b, t0, hb, -, hbd', -, -⟩ := hc
          rw [hn] at hb
          cases hb
          exact absurd hbd' hbd
        · split at h
          · rename_i t ht
            split at h
            · rename_i hta
              cases h
              obtain ⟨b, t0, hb, -, -, hft, hta0⟩ := hc
              rw [hn] at hb
              cases hb
              rw [ht] at hft
              cases hft
              exact absurd hta0 hta
            · rename_i hta
              obtain ⟨e, ha⟩ := rj_end_clean n t j' h hc
              subst e
              exact absurd ha hta
          · rename_i hnh
            cases h
            obtain ⟨b, t0, hb, -, -, hft, -⟩ := hc
            rw [hn] at hb
            cases hb
            exact (hnh t0 hft).elim

/-- **`rewrite-hop` never stops at a clean relay** (track O50q): it passes one (no parameter to check; the
substitution of no parameters asks no arguments, else the pass fails). -/
theorem rh_end_clean {bl : Map Blob} {rd : Nat → List Nat} : ∀ (n : Nat) (j j' : Jmp),
    rewriteHop bl rd n j = some j' → ¬ CleanRelay bl j'.there
  | 0, _, _, h, _ => by simp [rewriteHop] at h
  | n + 1, j, j', h, hc => by
    simp only [rewriteHop] at h
    obtain ⟨nex, hn, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i hbd
      cases h
      obtain ⟨b, t0, hb, -, hbd', -, -⟩ := hc
      rw [hn] at hb
      cases hb
      exact hbd hbd'
    · split at h
      · split at h
        · rename_i hall
          cases h
          obtain ⟨b, t0, hb, hp, -, -, -⟩ := hc
          rw [hn] at hb
          cases hb
          rw [hp] at hall
          simp at hall
        · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
          exact rh_end_clean n _ j' h hc
      · rename_i hnh
        cases h
        obtain ⟨b, t0, hb, -, -, hft, -⟩ := hc
        rw [hn] at hb
        cases hb
        exact hnh t0 hft

/-- The blocks of a chain rank at most its first (track O50q). -/
theorem sskChain_rank_mem {bl : Map Blob} {ρ : Nat → Nat}
    (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o) {x m : Nat} {l : List Nat}
    (hc : SskChain bl x l m) : ∀ y ∈ l, ρ y ≤ ρ x := by
  induction hc with
  | refl => exact fun _ h => absurd h List.not_mem_nil
  | @step x bx t l m hx _ ht _ _ ih =>
    intro y hy
    have h1 := hρ x bx t hx (by rw [ht]; simp [getJmps])
    rcases List.mem_append.mp hy with hy | hy
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih y hy) h1)
    · obtain rfl := List.mem_singleton.mp hy
      exact Nat.le_refl _

/-- A block of a chain out of a jump of a reachable block is not the entry (track O50q; acyclic). -/
theorem chain_mem_ne_zero {bl : Map Blob} (hA : Acyclic bl) {X : Nat} {bX : Blob} {j : Jmp} (hRX : Reach bl X)
    (hbX : HoonMap.get bl X = some bX) (hj : j ∈ getJmps bX.fin) {l : List Nat} {m : Nat}
    (hc : SskChain bl j.there l m) : ∀ y ∈ l, y ≠ 0 := by
  obtain ⟨ρ, hρ⟩ := hA
  intro y hy e
  have h1 := sskChain_rank_mem hρ hc y hy
  have h2 := hρ X bX j hbX hj
  have h3 := kc_rank_reach hρ hRX
  rw [e] at h1
  omega

/-- **`rewrite-jump` ends at a block without parameters** (track O50t), when the jump passes no arguments: every
block it visits is asked `par = []` (`?>` in the Hoon, `none` in the model). -/
theorem rj_end_par {bl : Map Blob} : ∀ (n : Nat) (j j' : Jmp), rewriteJump bl n j = some j' → j.args = [] →
    ∃ b, HoonMap.get bl j'.there = some b ∧ b.par = []
  | 0, _, _, h, _ => by simp [rewriteJump] at h
  | n + 1, j, j', h, ha => by
    simp only [rewriteJump] at h
    split at h
    · rename_i ha'
      exact absurd ha ha'
    · obtain ⟨nex, hn, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
      · rename_i hp
        have hp' : nex.par = [] := by simpa using hp
        split at h
        · cases h; exact ⟨nex, hn, hp'⟩
        · split at h
          · rename_i t _
            split at h
            · cases h; exact ⟨nex, hn, hp'⟩
            · rename_i hta
              exact rj_end_par n t j' h (by simpa using hta)
          · cases h; exact ⟨nex, hn, hp'⟩

/-- **A relay with arguments `M` into `Z`** (track O50t): no parameters, an empty body, a `%hop` to `Z` that passes
arguments: where `+rewrite-jump` stops at a relay (`rj_relay_args`). -/
def RelayArgs (bl : Map Blob) (M Z : Nat) : Prop :=
  ∃ bM t, HoonMap.get bl M = some bM ∧ bM.par = [] ∧ bM.body = [] ∧ bM.fin = Termin.hop t ∧ t.args ≠ [] ∧ t.there = Z

/-- **`rewrite-jump` stops at a relay only at one with arguments** (track O50t), for a jump without arguments (a test
side, `TwoNA`): the end has no parameters (`rj_end_par`) and is no clean relay (`rj_end_clean`). -/
theorem rj_relay_args {bl : Map Blob} {n : Nat} {j j' : Jmp} (h : rewriteJump bl n j = some j') (ha : j.args = [])
    (hb : SskByp bl j'.there) : ∃ Z, RelayArgs bl j'.there Z := by
  obtain ⟨b, hb', hp⟩ := rj_end_par n j j' h ha
  obtain ⟨bx, t, hx, hbd, ht, -⟩ := hb
  rw [hb'] at hx
  cases hx
  refine ⟨t.there, b, t, hb', hp, hbd, ht, fun hta => ?_, rfl⟩
  exact (rj_end_clean n j j' h ⟨b, t, hb', hp, hbd, ht, hta⟩).2 ha

/-- **OPEN (track O50t), kind STRUCTURAL FACT OF THE INPUT: the join a relay with arguments feeds has another live
entry at every level.**  At a reachable relay with arguments `M` into `Z` (`RelayArgs`), at every level `k` at
which a kept path reaches `Z`, a kept path reaches `Z` from a predecessor other than `M`.  At level `0` it says `Z`
has another reachable predecessor: `+remove-hops` merges a `%hop` into a block with one predecessor, and
`+alias` folds the decided tests whose dead sides would leave `M` the only live one at the higher levels.  Gives
`MidRelayStop` (`midRelayStop_of`).  Executed (`scratch-2026-12-09/track-o50t/R6.lean`, the `ge` levels `0`-`3`,
COPY on, meet mode one).  Real code (mode `KP`, the registered corpus, every map of the structural loop's trace): it
holds at all 482 maps of the 59 entries that finish (all 141 middle-step inputs; 127 maps have excluded edges, so it is
no consequence of empty levels), and (mode `KQ`) at the 6 middle-step inputs of the other two (entries 954, 549).  Failing maps (mode `KQ`): every `(level, M)` at which a stopping relay kept-dominates
a block fails it (the theorem), on O50j's loop middle steps 733 at 233 steps: 725 with `Z`'s other predecessors dead at
the level (behind a decided test side), 8 with `M` the one predecessor.  Kept (mode `KP`, O50j's 641 raw variants and
their 1,817 loop rounds): by `+remove-hops` (0 of 1,437) and `+remove-empty-middle` (0 of 1,584), NOT by
`+remove-useless-branching` (1 of 1,585: a test with twin relay sides, both passing `[some 99]` into a join with no
other predecessor, becomes a `%hop`, and the join is left with one, O50s's joined example), so it is a premise of the
middle step's input, not a field of `StInv`. -/
def RelayLive (bl : Map Blob) (cp ge : Bool) : Prop :=
  ∀ M Z k, Reach bl M → RelayArgs bl M Z → (∃ π, BPath bl (Z :: π) ∧ KeptPath (ExN bl true cp ge k) (Z :: π)) →
    ∃ Y π, Y ≠ M ∧ BPath bl (Z :: Y :: π) ∧ KeptPath (ExN bl true cp ge k) (Z :: Y :: π)

/-- A relay's one-step chain (track O50t). -/
theorem relayArgs_chain {bl : Map Blob} {M Z : Nat} (h : RelayArgs bl M Z) : SskChain bl M [M] Z := by
  obtain ⟨bM, t, hb, hp, hbd, ht, -, rfl⟩ := h
  exact SskChain.step (l := []) hb hbd ht (fun k hk => by rw [hp] at hk; cases hk) (SskChain.refl _)

/-- **`MidRelayStop` from `RelayLive`** (track O50t), acyclic, test sides passing no arguments (`TwoNA`): the rewrite
stops at a relay with arguments `M` into `Z` (`rj_relay_args`); a kept path to `q ≠ M` through `M` passes `Z`
(`sskChain_mem`), so `M` kept-dominates `Z` (`chainEnd_keptDom`); but `RelayLive` gives a kept path to `Z` from
another predecessor `Y`, and a path to `Y` through `M` would pass `Z` above `Y` (ranks). -/
theorem midRelayStop_of {fuel : Nat} {bl bl' : Map Blob} (hA : Acyclic bl) {cp ge : Bool}
    (hTw : ∀ X bX j, HoonMap.get bl X = some bX → j ∈ getJmps bX.fin → ∀ s v L, TestSide true s v L bX.fin →
      j.args = [])
    (hL : RelayLive bl cp ge) : MidRelayStop fuel bl bl' cp ge := by
  intro X bX s v j j' q k hRX hbX hj hT _ hrw hMb hqM _ ⟨π, hπ, hkπ⟩ hD
  have hρ' := hA
  obtain ⟨ρ, hρ⟩ := hρ'
  obtain ⟨Z, hRA⟩ := rj_relay_args hrw (hTw X bX j hbX hj s v _ hT) hMb
  have hRM : Reach bl j'.there := by
    obtain ⟨l, hl, -⟩ := rj_clean fuel j j' hrw
    exact ssk_chain_reach hl (Reach.jump hRX hbX hj)
  have hc := relayArgs_chain hRA
  have hZ : Z ∈ q :: π :=
    sskChain_mem hc (fun h => hqM (List.mem_singleton.mp h)) hπ (hD π hπ hkπ)
  have hMZ : KeptDom bl (ExN bl true cp ge k) j'.there Z :=
    chainEnd_keptDom hA hc (List.cons_ne_nil _ _) hD hπ hkπ hZ
  obtain ⟨Y, σ, hYM, hσ, hkσ⟩ := hL j'.there Z k hRM hRA (keptPath_at hπ hkπ Z hZ)
  have hMσ := hMZ (Y :: σ) hσ hkσ
  obtain ⟨bM, t, hbM, -, -, hft, -, htZ⟩ := hRA
  have hZM : ρ Z < ρ j'.there := htZ ▸ hρ j'.there bM t hbM (by rw [hft]; simp [getJmps])
  have hσ' : BPath bl (Y :: σ) := by cases hσ with | step h _ _ => exact h
  have hYZ : ρ Z < ρ Y := kc_path_rank hρ hσ rfl Y List.mem_cons_self
  rcases List.mem_cons.mp hMσ with e | hMσ
  · rw [e] at hZM
    exact Nat.lt_irrefl _ hZM
  have hZY := sskChain_mem hc (fun h => hYM (List.mem_singleton.mp h)) hσ' hMσ
  rcases List.mem_cons.mp hZY with e | hZY
  · rw [e] at hYZ
    exact Nat.lt_irrefl _ hYZ
  · have := kc_path_rank hρ hσ' rfl Z hZY
    omega

section mid
variable {fuel : Nat} {bl bl' : Map Blob}

/-- **A clean relay is unreachable after** (track O50q; O50p 7.2), when no block ends in `%lti` and every jump has
as many arguments as its target has parameters (`Compiler.ArityOK`, `RawInvAT`'s form): an edge after into it is the
rewrite of a test jump, which stops there only with arguments (`rj_end_clean`, against the arity), or of a `%hop`,
which never stops there (`rh_end_clean`); a `%lti` keeps its jumps. -/
theorem clean_unreach (hM : MidBlocks fuel bl bl') (hNL : NoLti bl) (hAr : Compiler.ArityOK bl) {y : Nat}
    (hc : CleanRelay bl y) (hy0 : y ≠ 0) : ¬ Reach bl' y := by
  intro hR
  cases hR with
  | zero => exact hy0 rfl
  | @jump Z bZ' j' _ hbZ hj' =>
    obtain ⟨b, f', hb, hf, rfl⟩ := hM.back hbZ
    have hcl : ∀ (j : Jmp), j ∈ getJmps b.fin → rewriteJump bl fuel j = some j' → False := fun j hj hrw => by
      obtain ⟨e, ha⟩ := rj_end_clean fuel j j' hrw hc
      rw [e] at hc
      obtain ⟨by', t, hby, hp, -⟩ := hc
      have hl := hAr Z b j by' hb hj hby
      rw [hp] at hl
      exact ha (List.eq_nil_of_length_eq_zero hl)
    generalize hfe : b.fin = f at hf hcl
    cases f with
    | hop t =>
      simp only [middleFin, Option.map_eq_some_iff] at hf
      obtain ⟨t', ht', rfl⟩ := hf
      simp only [getJmps, List.mem_singleton] at hj'
      subst hj'
      exact rh_end_clean fuel t _ ht' hc
    | clq s z o | eqq _ s z o | brn s z o | brz s z o =>
      simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hf
      obtain ⟨z', hz, o', ho, rfl⟩ := hf
      simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj'
      rcases hj' with rfl | rfl
      · exact hcl z (by simp [getJmps]) hz
      · exact hcl o (by simp [getJmps]) ho
    | lti n s z o => exact hNL Z b hb n s z o hfe
    | _ =>
      simp only [middleFin, Option.some.injEq] at hf
      subst hf
      simp [getJmps] at hj'

/-- **At a side `L` whose chain end `M` the pass keeps, `q` has a kid after, or `X` is `M`'s one kept predecessor
after**, with a kept path after, kept-dominating `q` after, and `M ≠ 0` dominates `q` after (meet mode `one = true`;
track O50p: generalized from `M = L`, a side the pass does not bypass).  `M` is no relay (track O50q: or is `q`
itself) and no relay of `L`'s chain `lL` is reachable after: `M` dominates `q` (`sskChain_dom`), so after too
(`mid_dom`; trivial at `q = M`), `L` dominates `M`
(`kc_dom_chain`), and every kept after-edge into `M` lifts (`MidKey`) to a kept segment from `X` or from the chain
(`relay_seg_pred`). -/
theorem mid_kid_pred (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) (ha : Acyclic bl') {ex : Nat → Nat → Prop}
    {cp ge : Bool} (hkey : MidKey bl bl' ex (ExU bl' true cp ge) (KidAt bl' (ExU bl' true cp ge) true false cp))
    {q s v L X M : Nat} {lL : List Nat} {bX : Blob} (hdom : Dom bl L q) (hO : OnlyPred bl ex L X)
    (hRX : Reach bl X) (hbX : HoonMap.get bl X = some bX) (hT : TestSide false s v L bX.fin)
    (hlL : SskChain bl L lL M) (hMb : ¬ SskByp bl M ∨ q = M) (hun : ∀ y ∈ lL, ¬ Reach bl' y)
    (hq : ∃ π, BPath bl' (q :: π) ∧ KeptPath (ExU bl' true cp ge) (q :: π)) :
    KidAt bl' (ExU bl' true cp ge) true false cp q ∨
      ((∃ π, BPath bl' (X :: π) ∧ KeptPath (ExU bl' true cp ge) (X :: π)) ∧ KeptDom bl' (ExU bl' true cp ge) X q ∧
        Dom bl' M q ∧ OnlyPred bl' (ExU bl' true cp ge) M X ∧ M ≠ 0) := by
  have ⟨ρ, hρ⟩ := hA
  obtain ⟨π, hπ, hk⟩ := hq
  have hRq' : Reach bl' q := ssk_bpath_reach hπ q List.mem_cons_self
  have hRq : Reach bl q := ssk_mid_reach hM hRq'
  have hdM : Dom bl M q := sskChain_dom hlL (fun h => hun q h hRq') hdom
  have hdM' : Dom bl' M q := by
    rcases hMb with h | rfl
    · exact mid_dom hM hdM h
    · exact fun _ _ => List.mem_cons_self
  have hLM : Dom bl L M := kc_dom_chain hρ hRq hdom hdM (sskChain_rank hρ hlL).1
  by_cases hdK : KidAt bl' (ExU bl' true cp ge) true false cp M
  · exact Or.inl (kidAt_dom hdK (dom_kept hdM'))
  have hXh : ∀ bX0 t, HoonMap.get bl X = some bX0 → bX0.fin ≠ Termin.hop t := by
    intro bX0 t hb0 e
    rw [hbX] at hb0
    cases hb0
    rw [e] at hT
    simp [TestSide] at hT
  have hO' : OnlyPred bl' (ExU bl' true cp ge) M X := by
    intro p b' j' hRp hb hj he hn
    have hk' : ∃ π, BPath bl' (p :: π) ∧ KeptPath (ExU bl' true cp ge) (p :: π) :=
      Classical.byContradiction fun h' => hn (exU_of_noKept ha hRp h')
    obtain ⟨bP, j, l, hbP, hj0, hl, hkl⟩ := hkey p b' j' hk' hb hj (he ▸ hn) (he ▸ hdK)
    rw [he] at hl hkl
    rcases relay_seg_pred hA hlL hLM hO hXh (ssk_mid_reach hM hRp) hbP hj0 rfl hl hkl List.mem_cons_self with
      e | hpL
    · exact e
    · exact absurd hRp (hun p hpL)
  have hM0 : M ≠ 0 := by
    obtain ⟨⟨jL, hjL, heL⟩, -⟩ := kg_side_jmp hT
    have hL0 : L ≠ 0 := kc_ne_zero hρ hRX hbX hjL heL
    intro e
    subst e
    exact hL0 (List.mem_singleton.mp (hLM [] BPath.start))
  obtain ⟨p, b', j', ⟨π', hπ', hk'⟩, hb', hj', he', hn'⟩ := keptPath_into hπ hk M (hdM' π hπ) hM0
  have hRp : Reach bl' p := ssk_bpath_reach hπ' p List.mem_cons_self
  have e := hO' p b' j' hRp hb' hj' he' hn'
  subst e
  exact Or.inr ⟨⟨π', hπ', hk'⟩, keptDom_trans (keptDom_of_only hO' hM0) (dom_kept hdM'), hdM', hO', hM0⟩

/-- **`Behind` through the pass at a bypassed side** (track O50p; O50o 7.2): at a relay `L` on the side `s = v` of
`X`'s test, the pass rewrites `X`'s jump to the end `M` of `L`'s chain `lL` (`mid_test_rw`).  The relays of `lL` are
clean (`rj_clean`), so unreachable after under `NoLti` and the arity (`clean_unreach`); so `M` dominates `q`
(`sskChain_dom`), and by `MidRelayStop` `M` is no relay unless `M = q` (track O50r).  If `M` is `X`'s side after, `q`
lies behind it after or has a kid after (`mid_kid_pred`); if `X`'s other side is joined to `M` too, its chain passes
`L` (`sskChain_into`; it cannot start in `L`'s chain, `X` is no relay), the JOINED case of `mid_behind`, returned. -/
theorem mid_relay_side (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) (ha : Acyclic bl') {cp ge : Bool} {m : Nat}
    (hkey : MidKey bl bl' (ExN bl true cp ge m) (ExU bl' true cp ge) (KidAt bl' (ExU bl' true cp ge) true false cp))
    (hNA : NoLti bl ∧ Compiler.ArityOK bl) (hRS : MidRelayStop fuel bl bl' cp ge)
    {q s v L X : Nat} {bX : Blob} (hq : ∃ π, BPath bl' (q :: π) ∧ KeptPath (ExU bl' true cp ge) (q :: π))
    (hdom : Dom bl L q) (hO : OnlyPred bl (ExN bl true cp ge m) L X) (hRX : Reach bl X)
    (hbX : HoonMap.get bl X = some bX) (hT : TestSide false s v L bX.fin) (hLb : SskByp bl L) :
    MidRes bl bl' cp ge m q s v ∨
    ∃ M lL, SskChain bl L lL M ∧ (¬ SskByp bl M ∨ q = M) ∧ (∀ y ∈ lL, ¬ Reach bl' y) ∧
      ∃ jo ∈ getJmps bX.fin, jo.there ≠ L ∧ ∃ lo, SskChain bl jo.there lo L := by
  obtain ⟨f', hf, hbX'⟩ := (hM X).2 bX hbX
  obtain ⟨j, j', hj, hjL, hrw, hT'⟩ := mid_test_rw hf hT
  obtain ⟨lL, hlL0, hcl⟩ := rj_clean fuel j j' hrw
  have hun : ∀ y ∈ lL, ¬ Reach bl' y := fun y hy =>
    clean_unreach hM hNA.1 hNA.2 (hcl y hy) (chain_mem_ne_zero hA hRX hbX hj hlL0 y hy)
  have hlL : SskChain bl L lL j'.there := hjL ▸ hlL0
  have hRq' : Reach bl' q := by
    obtain ⟨π, hπ, -⟩ := hq
    exact ssk_bpath_reach hπ q List.mem_cons_self
  have hMb : ¬ SskByp bl j'.there ∨ q = j'.there := by
    by_cases hMq : q = j'.there
    · exact Or.inr hMq
    obtain ⟨p, hp⟩ := awi_reach_bpath (ssk_mid_reach hM hRq')
    exact Or.inl fun hMr => hRS X bX s v j j' q 0 hRX hbX hj (hjL ▸ kc_side_true hT) (hjL ▸ hLb) hrw hMr hMq hRq'
      ⟨p, hp, keptPath_of_none (fun _ _ h => h) _⟩ (dom_kept (sskChain_dom hlL (fun h => hun q h hRq') hdom))
  generalize j'.there = M at hlL hT' hlL0 hMb
  rcases hT' with hTM | ⟨jo, hjo, hne, lo, hlo⟩
  · rcases mid_kid_pred hM hA ha hkey hdom hO hRX hbX hT hlL hMb hun hq with h | ⟨⟨π, hπ, -⟩, -, hdM', hO', -⟩
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inl (Src.behind ⟨M, X, { bX with fin := f' }, hdM', hO',
        ssk_bpath_reach hπ X List.mem_cons_self, hbX', hTM⟩))
  · have ⟨ρ, hρ⟩ := hA
    have hdM : Dom bl M q := sskChain_dom hlL (fun h => hun q h hRq') hdom
    have hLM : Dom bl L M := kc_dom_chain hρ (ssk_mid_reach hM hRq') hdom hdM (sskChain_rank hρ hlL).1
    rcases sskChain_into hA hlL hLM hlo List.mem_cons_self (Reach.jump hRX hbX hjo) with hin | ⟨lo1, hlo1⟩
    · exfalso
      obtain ⟨bx, t, hx, -, ht, -⟩ :=
        ssk_chain_byp hlL X (sskChain_pred_mem hA hlL hLM _ hin hne X bX jo hRX hbX hjo rfl)
      rw [hbX] at hx
      cases hx
      rw [ht] at hT
      simp [TestSide] at hT
    · exact Or.inr ⟨M, lL, hlL, hMb, hun, jo, hjo, hne, lo1, hlo1⟩

/-- **`Behind` through the pass, with its JOINED case resolved** (track O50l): at level `j`, given the transport at
the blocks above `q` one level lower (`ihX`) and the kid transport one level lower (`hKT`): the side `L` bypassable
is `mid_relay_side` (track O50r: given `NoLti`, the arity and `MidRelayStop`); otherwise `mid_behind`, and its JOINED
case by `joined_side` (none at level `0`). -/
theorem mid_behind_res (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) (ha : Acyclic bl') {ρ : Nat → Nat}
    (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o) {cp ge : Bool}
    (hcp : cp = true) {j : Nat}
    (hkey : MidKey bl bl' (ExN bl true cp ge j) (ExU bl' true cp ge) (KidAt bl' (ExU bl' true cp ge) true false cp))
    (hKT : ∀ k < j, ∀ G, (∃ π, BPath bl' (G :: π) ∧ KeptPath (ExU bl' true cp ge) (G :: π)) →
      KidAt bl (ExN bl true cp ge k) true false cp G → KidAt bl' (ExU bl' true cp ge) true false cp G)
    (hNA : NoLti bl ∧ Compiler.ArityOK bl) (hRS : MidRelayStop fuel bl bl' cp ge) {q s v : Nat} (hRq : Reach bl q)
    (ihX : ∀ k < j, ∀ x, Reach bl x → ρ q < ρ x → Src bl (ExN bl true cp ge k) true false cp x s v →
      (∃ π, BPath bl' (x :: π) ∧ KeptPath (ExU bl' true cp ge) (x :: π)) → MidRes bl bl' cp ge k x s v)
    (h : Behind bl (ExN bl true cp ge j) q s v)
    (hq : ∃ π, BPath bl' (q :: π) ∧ KeptPath (ExU bl' true cp ge) (q :: π)) : MidRes bl bl' cp ge j q s v := by
  obtain ⟨L, X, bX, hdom, hO, hRX, hbX, hT⟩ := h
  have hside : MidRes bl bl' cp ge j q s v ∨ ∃ M lL, SskChain bl L lL M ∧ (¬ SskByp bl M ∨ q = M) ∧
      (∀ y ∈ lL, ¬ Reach bl' y) ∧ ∃ jo ∈ getJmps bX.fin, jo.there ≠ L ∧ ∃ lo, SskChain bl jo.there lo L := by
    by_cases hLb : SskByp bl L
    · exact mid_relay_side hM hA ha hkey hNA hRS hq hdom hO hRX hbX hT hLb
    rcases mid_behind hM hA ha hkey hdom hO hRX hbX hT hLb hq with h | h | ⟨jo, hjo, hne, lo, hlo⟩
    · exact Or.inl (Or.inl (Src.behind h))
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr ⟨L, [], SskChain.refl L, Or.inl hLb, fun _ h => absurd h List.not_mem_nil, jo, hjo, hne, lo, hlo⟩
  rcases hside with h | ⟨M, lL, hlL, hMb, hun, jo, hjo, hne, lo, hlo⟩
  · exact h
  cases j with
  | zero => exact (joined_zero hO hRX hbX hT hjo hne hlo).elim
  | succ k =>
    obtain ⟨⟨jL, hjL, heL⟩, -⟩ := kg_side_jmp hT
    have hL0 : L ≠ 0 := kc_ne_zero hρ hRX hbX hjL heL
    have hKD : KeptDom bl (ExN bl true cp ge (k + 1)) X q := keptDom_trans (keptDom_of_only hO hL0) (dom_kept hdom)
    have hlt : ρ q < ρ X := by
      have h1 := kc_dom_rank hρ hdom hRq
      have h2 := hρ X bX jL hbX hjL
      rw [heL] at h2
      omega
    rcases joined_side hcp hO hRX hbX hT hjo hne hlo with hk | hs | h3 | h4
    · rcases mid_kid_pred hM hA ha hkey hdom hO hRX hbX hT hlL hMb hun hq with hq' | ⟨hkX, hXq, -, -, -⟩
      · exact Or.inr (Or.inl hq')
      · exact Or.inr (Or.inl (kidAt_dom (hKT k (Nat.lt_succ_self k) X hkX hk) hXq))
    · rcases mid_kid_pred hM hA ha hkey hdom hO hRX hbX hT hlL hMb hun hq with hq' | ⟨hkX, hXq, hdM', hO', hM0⟩
      · exact Or.inr (Or.inl hq')
      rcases ihX k (Nat.lt_succ_self k) X hRX hlt hs hkX with hX | hX | hX
      · exact Or.inl (meet_of_only hM0 hdM' hO' hq hX)
      · exact Or.inr (Or.inl (kidAt_dom hX hXq))
      · exact Or.inr (Or.inr (midJoined_up (Nat.le_succ k) hX hKD))
    · exact Or.inr (Or.inr ⟨k, L, X, bX, s, jo, lo, Nat.le_refl _, MovReg.refl s, dom_kept hdom, hO, hRX, hbX, hT, hjo,
        hne, hlo, Or.inl h3⟩)
    · exact Or.inr (Or.inr ⟨k, L, X, bX, s, jo, lo, Nat.le_refl _, MovReg.refl s, dom_kept hdom, hO, hRX, hbX, hT, hjo,
        hne, hlo, Or.inr h4⟩)

/-- A transport result of O50i's lemmas is a `MidRes`. -/
theorem midRes_of {cp ge : Bool} {m q s v : Nat}
    (h : Src bl' (ExU bl' true cp ge) true false cp q s v ∨ KidAt bl' (ExU bl' true cp ge) true false cp q) :
    MidRes bl bl' cp ge m q s v :=
  h.elim Or.inl fun h => Or.inr (Or.inl h)

/-- **`mid_src` by strong induction on the rank `ρ 0 - ρ q`** (track O50l), with the induction on the `Src`
derivation inside (its blocks lie above `q`: `ρ q ≤ ρ`).  `Behind`: `mid_behind_res` (its JOINED case asks the
rank IH at the test block one level lower); `%mov`: `mid_mov`; the meet: `mid_meet_direct`, or the residual at its
kept predecessor carried down (`OnlyPred` at the join), or the open `MidSrcByp`; `Src.param` does not occur
(`pz = false`); `Src.copy`: the open `MidSrcCopy`. -/
theorem mid_src_n (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) (ha : Acyclic bl') {ρ : Nat → Nat}
    (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o) {cp ge : Bool}
    (hcp : cp = true) {m : Nat}
    (hkey : ∀ j ≤ m, MidKey bl bl' (ExN bl true cp ge j) (ExU bl' true cp ge)
      (KidAt bl' (ExU bl' true cp ge) true false cp))
    (hKT : ∀ j < m, ∀ G, (∃ π, BPath bl' (G :: π) ∧ KeptPath (ExU bl' true cp ge) (G :: π)) →
      KidAt bl (ExN bl true cp ge j) true false cp G → KidAt bl' (ExU bl' true cp ge) true false cp G)
    (hB : ∀ j ≤ m, MidSrcByp bl bl' cp ge j) (hC : ∀ j ≤ m, MidSrcCopy bl bl' cp ge j)
    (hNA : NoLti bl ∧ Compiler.ArityOK bl) (hRS : MidRelayStop fuel bl bl' cp ge) :
    ∀ n j q s v, j ≤ m → Reach bl q → ρ 0 - ρ q < n → Src bl (ExN bl true cp ge j) true false cp q s v →
      (∃ π, BPath bl' (q :: π) ∧ KeptPath (ExU bl' true cp ge) (q :: π)) → MidRes bl bl' cp ge j q s v
  | 0, _, _, _, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, j, q, s, v, hj, hRq, hn, h, hq => by
    have ih : ∀ k ≤ m, ∀ x s' v', Reach bl x → ρ q < ρ x → Src bl (ExN bl true cp ge k) true false cp x s' v' →
        (∃ π, BPath bl' (x :: π) ∧ KeptPath (ExU bl' true cp ge) (x :: π)) → MidRes bl bl' cp ge k x s' v' :=
      fun k hk x s' v' hRx hlt hs hkx => by
        have := kc_rank_reach hρ hRx
        exact mid_src_n hM hA ha hρ hcp hkey hKT hB hC hNA hRS n k x s' v' hk hRx (by omega) hs hkx
    have key : ∀ {q' s' v'}, Src bl (ExN bl true cp ge j) true false cp q' s' v' → Reach bl q' → ρ q ≤ ρ q' →
        (∃ π, BPath bl' (q' :: π) ∧ KeptPath (ExU bl' true cp ge) (q' :: π)) → MidRes bl bl' cp ge j q' s' v' := by
      intro q' s' v' h'
      induction h' with
      | behind hb =>
        intro hR hle hk
        exact mid_behind_res hM hA ha hρ hcp (hkey j hj) (fun k hk => hKT k (by omega)) hNA hRS hR
          (fun k hk x hRx hlt hs hkx => ih k (by omega) x _ _ hRx (by omega) hs hkx) hb hk
      | @mov q1 s1 v1 D u bD hRD hDq hbD hmv _ ihD =>
        intro hR hle hk
        have hnb : ¬ SskByp bl D := fun ⟨bx, _, hx, hbd, _⟩ => by
          rw [hbD] at hx
          cases hx
          rw [hbd] at hmv
          cases hmv
        have hd' : Dom bl' D q1 := mid_dom hM hDq hnb
        obtain ⟨π, hπ, hkπ⟩ := hk
        have hle' : ρ q ≤ ρ D := Nat.le_trans hle (kc_dom_rank hρ hDq hR)
        rcases ihD hRD hle' (keptPath_at hπ hkπ D (hd' π hπ)) with h | h | h
        · exact midRes_of (mid_mov hM hDq hbD hmv ⟨π, hπ, hkπ⟩ (Or.inl h))
        · exact midRes_of (mid_mov hM hDq hbD hmv ⟨π, hπ, hkπ⟩ (Or.inr h))
        · exact Or.inr (Or.inr (midJoined_mov hRD hbD hmv h (dom_kept hDq)))
      | @meet q1 s1 v1 J E0 bE0 j0 hJ0 hJq hRE0 hbE0 hj0 he0 hs0 _ hone ih0 _ =>
        intro hR hle hk
        have hO : OnlyPred bl (ExN bl true cp ge j) J E0 := hone rfl
        have hle0 : ρ q ≤ ρ E0 := by
          have h1 := kc_dom_rank hρ hJq hR
          have h2 := hρ E0 bE0 j0 hbE0 hj0
          rw [he0] at h2
          omega
        by_cases hbyp : SskByp bl J ∨ SskByp bl E0
        · exact hB j hj q1 s1 v1 J E0 bE0 j0 hk hJ0 hJq hRE0 hbE0 hj0 he0 hs0 hO hbyp
            (fun hk0 => ih0 hRE0 hle0 hk0)
        have hJb : ¬ SskByp bl J := fun h => hbyp (Or.inl h)
        have hE0h : ¬ SskByp bl E0 := fun h => hbyp (Or.inr h)
        by_cases hMJ : MidJoined bl true cp ge j E0 s1 v1
        · exact Or.inr (Or.inr (midJoined_up (Nat.le_refl j) hMJ
            (keptDom_trans (keptDom_of_only hO hJ0) (dom_kept hJq))))
        exact midRes_of (mid_meet_direct hM ha (hkey j hj) hJ0 hJq hJb hbE0 hE0h hO
          (fun hk0 => (ih0 hRE0 hle0 hk0).elim Or.inl fun h => h.elim Or.inr fun h' => absurd h' hMJ) hk)
      | param hpz => exact absurd hpz Bool.false_ne_true
      | @copy q1 s1 v1 J k E0 u0 bJ _ hJ0 hJq hbJ hpar hnone hE0 hs0 hall ih0 ihall =>
        intro hR hle hk
        have hJE : ∀ E a, EdgeIn bl J k E a → Reach bl E ∧ ρ q ≤ ρ E := by
          intro E a ⟨bE, j', hRE, hbE, hj', he', _⟩
          refine ⟨hRE, ?_⟩
          have h1 := kc_dom_rank hρ hJq hR
          have h2 := hρ E bE j' hbE hj'
          rw [he'] at h2
          omega
        exact (hC j hj) q1 s1 v1 J k E0 u0 bJ hk hJ0 hJq hbJ hpar hnone hE0 hs0 hall
          (fun hk0 => ih0 (hJE _ _ hE0).1 (hJE _ _ hE0).2 hk0)
          (fun E u hE hn hkE => ihall E u hE hn (hJE _ _ hE).1 (hJE _ _ hE).2 hkE)
    exact key h hRq (Nat.le_refl _) hq

/-- **`mid_src`: the `Src` transport through `+remove-empty-middle`** (track O50l; O50i 7.2), meet mode `one = true`,
COPY decisions on, any `ge`: a block a kept path reaches after that knows `s = v` before at level `m` knows it after
(over the union `ExU bl'`), or has a kid after, or lies under the JOINED residual (`MidJoined`).  Given: the key step
at every level up to `m`, the kid transport below `m`, the two OPEN cases `MidSrcByp`, `MidSrcCopy`, and (track O50r)
`NoLti` and the arity `Compiler.ArityOK` of the map before (`Compiler.MidKeeps` asks both) and the OPEN STRUCTURAL
FACT `MidRelayStop`. -/
theorem mid_src (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) (ha : Acyclic bl') {cp ge : Bool} (hcp : cp = true)
    {m : Nat}
    (hkey : ∀ j ≤ m, MidKey bl bl' (ExN bl true cp ge j) (ExU bl' true cp ge)
      (KidAt bl' (ExU bl' true cp ge) true false cp))
    (hKT : ∀ j < m, ∀ G, (∃ π, BPath bl' (G :: π) ∧ KeptPath (ExU bl' true cp ge) (G :: π)) →
      KidAt bl (ExN bl true cp ge j) true false cp G → KidAt bl' (ExU bl' true cp ge) true false cp G)
    (hB : ∀ j ≤ m, MidSrcByp bl bl' cp ge j) (hC : ∀ j ≤ m, MidSrcCopy bl bl' cp ge j)
    (hNA : NoLti bl ∧ Compiler.ArityOK bl) (hRS : MidRelayStop fuel bl bl' cp ge) {q s v : Nat}
    (h : Src bl (ExN bl true cp ge m) true false cp q s v)
    (hq : ∃ π, BPath bl' (q :: π) ∧ KeptPath (ExU bl' true cp ge) (q :: π)) : MidRes bl bl' cp ge m q s v := by
  have hA' := hA
  obtain ⟨ρ, hρ⟩ := hA'
  have hRq : Reach bl q := by
    obtain ⟨π, hπ, -⟩ := hq
    exact ssk_mid_reach hM (ssk_bpath_reach hπ q List.mem_cons_self)
  exact mid_src_n hM hA ha hρ hcp hkey hKT hB hC hNA hRS _ m q s v (Nat.le_refl m) hRq (Nat.lt_succ_self _) h hq

end mid

#check @keptPath_at
#check @keptDom_of_only
#check @MovReg
#check @MidJoined
#check @midJoined_mov
#check @MidRes
#check @MidSrcByp
#check @MidRelayStop
#check @sskChain_pred_mem
#check @relay_seg_pred
#check @mid_relay_side
#check @sskChain_into
#check @mid_kid_pred
#check @MidSrcCopy
#check @midJoined_up
#check @joined_zero
#check @bpath_succ
#check @sskChain_rank
#check @sskChain_dom
#check @sskChain_end_pred
#check @mid_kid_pred
#check @mid_behind_res
#check @midRes_of
#check @mid_src_n
#check @mid_src
#check @sskChain_mem
#check @sskChain_keptDom
#check @sskChain_start_mem
#check @chain_seg_first
#check @chain_seg_mem
#check @keptPath_splice
#check @chainEnd_keptDom
#check @chainEnd_pred
#check @CleanRelay
#check @rj_clean
#check @rj_end_clean
#check @rh_end_clean
#check @sskChain_rank_mem
#check @chain_mem_ne_zero
#check @clean_unreach
#check @rj_end_par
#check @RelayArgs
#check @rj_relay_args
#check @RelayLive
#check @relayArgs_chain
#check @midRelayStop_of

end Opt
end SkaModel
end Formalization
