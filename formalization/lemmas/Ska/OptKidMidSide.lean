import lemmas.Ska.OptKidMidGuard

/-!
# `MidTestSide` from `mid_src` and the guard transport (track O50n)

O50h reduced the key step's level induction to `MidTestSide`: a kept after-edge `P → Y'` out of a block without a
kid must have a jump of `P` rewriting to `Y'` without `SideBad`.  This file proves it (`midTestSide_of`) by cases on
the jump `j` of `P` that `+remove-empty-middle` rewrites to `Y'` (`mid_jmp_side`):

* **the other side of `P` joined** to `Y'` too: the open `MidTwinTest`;
* **a decided side** (`SideBad`'s first case: `P` knows the other side before): `mid_src` at `P` gives the fact
  after (then `exU_test` excludes the edge after), or a kid after (`exU_kid`), or the JOINED residual at `P`: the
  open `MidJoinedTest`;
* **a COPY kid guarded at the relay** `j.there` (`SideBad`'s second case): the open `MidRelayTest`;
* **a COPY guard as an edge at `P`** (`SideBad`'s third case, `ge`): `MidGuardTest`, proved (`midGuardTest_of`) by
  `mid_guardEdge` with `T = P` (`Dom J P` is the guard's own clause) from the open `MidCoreAfter`, the COPY core's
  passage (its kid and join not bypassable, its predecessor's test not joined, and its knowledge after).

Aim 0 of the track (executed, `scratch-2026-12-09/track-o50n/N.lean`): the runner's `guardEdge` reads the FULL
dominators already (`liveCtx` changes only the predecessors, so every level's `dl` is the map's), so `GuardEdge`
keeps `Dom`; the rerun with the map's `dl` passed explicitly gives O50m's counts.
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedSectionVars false

section mid
variable {fuel : Nat} {bl bl' : Map Blob}

/-- **`rewrite-jump` stops at a block that is not bypassable** (track O50n): the jump is unchanged. -/
theorem rj_stop : ∀ (n : Nat) (j j' : Jmp), rewriteJump bl n j = some j' → ¬ SskByp bl j.there → j' = j
  | 0, _, _, h, _ => by simp [rewriteJump] at h
  | n + 1, j, j', h, hn0 => by
    simp only [rewriteJump] at h
    split at h
    · cases h; rfl
    · obtain ⟨nex, hn, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
      · rename_i hp
        split at h
        · cases h; rfl
        · rename_i hb
          split at h
          · rename_i t ht
            split at h
            · cases h; rfl
            · exfalso
              have hp' : nex.par = [] := by simpa using hp
              exact hn0 ⟨nex, t, hn, by simpa using hb, ht, fun k hk => by rw [hp'] at hk; cases hk⟩
          · cases h; rfl

/-- **`rewrite-hop` stops at a block that is not bypassable** (track O50n): the jump is unchanged. -/
theorem rh_stop : ∀ (n : Nat) (j j' : Jmp), rewriteHop bl (readersOf bl) n j = some j' → ¬ SskByp bl j.there →
    j' = j
  | 0, _, _, h, _ => by simp [rewriteHop] at h
  | n + 1, j, j', h, hn0 => by
    simp only [rewriteHop] at h
    obtain ⟨nex, hn, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h; rfl
    · rename_i hb
      split at h
      · rename_i t ht
        split at h
        · cases h; rfl
        · rename_i hall
          exfalso
          have hbody : nex.body = [] := by simpa using hb
          have hall' : (nex.par.all fun p => (readersOf bl p).all (· = j.there)) = true := by simpa using hall
          exact hn0 ⟨nex, t, hn, hbody, ht, fun k hk => ⟨j.there, nex, t, hn, hbody, ht, hk, hall'⟩⟩
      · cases h; rfl

/-- **A jump after and the jump before it rewrites** (track O50n): every jump `j'` of the new end is the rewrite of a
jump `j` of the old end (its chain of bypassed blocks ends at `j'.there`; `j'` is `j` itself when `j.there` is not
bypassable: `rj_stop`, `rh_stop`), and either another jump of the old end,
with another target, chains to `j'.there` too (the test is JOINED there), or every test side of `j.there` before is
the same test side of `j'.there` after. -/
theorem mid_jmp_side {f f' : Termin} (h : middleFin bl (readersOf bl) fuel f = some f') {j' : Jmp}
    (hj' : j' ∈ getJmps f') :
    ∃ j ∈ getJmps f, ∃ l, SskChain bl j.there l j'.there ∧ (¬ SskByp bl j.there → j' = j) ∧
      ((∃ jo ∈ getJmps f, jo.there ≠ j.there ∧ ∃ lo, SskChain bl jo.there lo j'.there) ∨
        ∀ all r d, TestSide all r d j.there f → TestSide all r d j'.there f') := by
  have hnt : ∀ {g : Termin}, (∀ all r d L, ¬ TestSide all r d L g) → ∀ (j : Jmp) (l : List Nat),
      SskChain bl j.there l j'.there →
      ((∃ jo ∈ getJmps g, jo.there ≠ j.there ∧ ∃ lo, SskChain bl jo.there lo j'.there) ∨
        ∀ all r d, TestSide all r d j.there g → TestSide all r d j'.there f') :=
    fun hg _ _ _ => Or.inr fun all r d hT => absurd hT (hg all r d _)
  cases f with
  | hop t =>
    simp only [middleFin, Option.map_eq_some_iff] at h
    obtain ⟨t', ht', rfl⟩ := h
    obtain ⟨⟨l, hl⟩, -⟩ := ssk_rh fuel t t' ht'
    simp only [getJmps, List.mem_singleton] at hj'
    subst hj'
    exact ⟨t, by simp [getJmps], l, hl, rh_stop fuel t _ ht', hnt (fun _ _ _ _ h => by simp [TestSide] at h) t l hl⟩
  | clq s z o | eqq _ s z o =>
    simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    obtain ⟨⟨lz, hlz⟩, -⟩ := ssk_rj fuel z z' hz
    obtain ⟨⟨lo, hlo⟩, -⟩ := ssk_rj fuel o o' ho
    simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl | rfl
    · exact ⟨z, by simp [getJmps], lz, hlz, rj_stop fuel z _ hz, hnt (fun _ _ _ _ h => by simp [TestSide] at h) z lz hlz⟩
    · exact ⟨o, by simp [getJmps], lo, hlo, rj_stop fuel o _ ho, hnt (fun _ _ _ _ h => by simp [TestSide] at h) o lo hlo⟩
  | brn s z o =>
    simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    obtain ⟨⟨lz, hlz⟩, -⟩ := ssk_rj fuel z z' hz
    obtain ⟨⟨lo, hlo⟩, -⟩ := ssk_rj fuel o o' ho
    simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl | rfl
    · refine ⟨z, by simp [getJmps], lz, hlz, rj_stop fuel z _ hz, ?_⟩
      by_cases e : o'.there = j'.there ∧ o.there ≠ z.there
      · exact Or.inl ⟨o, by simp [getJmps], e.2, lo, e.1 ▸ hlo⟩
      · refine Or.inr fun all r d hT => ?_
        obtain ⟨rfl, hT⟩ := hT
        refine ⟨rfl, ?_⟩
        rcases hT with ⟨rfl, -, hne⟩ | ⟨-, -, hne⟩
        · exact Or.inl ⟨rfl, rfl, fun h => e ⟨h, hne⟩⟩
        · exact absurd rfl hne
    · refine ⟨o, by simp [getJmps], lo, hlo, rj_stop fuel o _ ho, ?_⟩
      by_cases e : z'.there = j'.there ∧ z.there ≠ o.there
      · exact Or.inl ⟨z, by simp [getJmps], e.2, lz, e.1 ▸ hlz⟩
      · refine Or.inr fun all r d hT => ?_
        obtain ⟨rfl, hT⟩ := hT
        refine ⟨rfl, ?_⟩
        rcases hT with ⟨-, -, hne⟩ | ⟨rfl, -, hne⟩
        · exact absurd rfl hne
        · exact Or.inr ⟨rfl, rfl, fun h => e ⟨h, hne⟩⟩
  | brz s z o =>
    simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    obtain ⟨⟨lz, hlz⟩, -⟩ := ssk_rj fuel z z' hz
    obtain ⟨⟨lo, hlo⟩, -⟩ := ssk_rj fuel o o' ho
    simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl | rfl
    · refine ⟨z, by simp [getJmps], lz, hlz, rj_stop fuel z _ hz, ?_⟩
      by_cases e : o'.there = j'.there ∧ o.there ≠ z.there
      · exact Or.inl ⟨o, by simp [getJmps], e.2, lo, e.1 ▸ hlo⟩
      · refine Or.inr fun all r d hT => ?_
        obtain ⟨rfl, hT⟩ := hT
        refine ⟨rfl, ?_⟩
        rcases hT with ⟨rfl, -, hne⟩ | ⟨-, -, -, hne⟩
        · exact Or.inl ⟨rfl, rfl, fun h => e ⟨h, hne⟩⟩
        · exact absurd rfl hne
    · refine ⟨o, by simp [getJmps], lo, hlo, rj_stop fuel o _ ho, ?_⟩
      by_cases e : z'.there = j'.there ∧ z.there ≠ o.there
      · exact Or.inl ⟨z, by simp [getJmps], e.2, lz, e.1 ▸ hlz⟩
      · refine Or.inr fun all r d hT => ?_
        obtain ⟨rfl, hT⟩ := hT
        refine ⟨rfl, ?_⟩
        rcases hT with ⟨-, -, hne⟩ | ⟨ha, rfl, -, hne⟩
        · exact absurd rfl hne
        · exact Or.inr ⟨ha, rfl, rfl, fun h => e ⟨h, hne⟩⟩
  | _ =>
    simp only [middleFin, Option.some.injEq] at h
    subst h
    exact ⟨j', hj', [], SskChain.refl _, fun _ => rfl,
      hnt (fun _ _ _ _ h => by simp [TestSide] at h) j' [] (SskChain.refl _)⟩

/-- **A tested register is not bypassable** (track O50o): `Byp s` makes the relay that has `s` as a parameter the
only reader of `s` (`readersOf`), but `q` reads it in its test (`mem_readersOf`), and `q`'s end is no `%hop`. -/
theorem testSide_not_byp {all : Bool} {q s v K : Nat} {bq : Blob} (hbq : HoonMap.get bl q = some bq)
    (hT : TestSide all s v K bq.fin) : ¬ Byp bl s := by
  rintro ⟨m, bm, t, hm, -, hfin, hsm, hall⟩
  have hs : s ∈ blobRegs bq := fin_blobRegs (by
    cases h : bq.fin <;> rw [h] at hT <;> simp [TestSide] at hT <;> simp [finRegs, hT.1])
  have e : q = m := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall s hsm) q (mem_readersOf hbq hs))
  subst e
  rw [hbq] at hm
  cases hm
  rw [hfin] at hT
  simp [TestSide] at hT

/-- **A join whose parameter some block tests is no relay** (track O50o; O50n 7.2): its parameters would all be
bypassable (`SskByp`), and a tested register is not (`testSide_not_byp`). -/
theorem not_sskByp_tested {all : Bool} {J kp q s v K : Nat} {bJ bq : Blob} (hbJ : HoonMap.get bl J = some bJ)
    (hkp : bJ.par[kp]? = some s) (hbq : HoonMap.get bl q = some bq) (hT : TestSide all s v K bq.fin) :
    ¬ SskByp bl J := by
  rintro ⟨bx, t, hx, -, -, hpar⟩
  rw [hbJ] at hx
  cases hx
  exact testSide_not_byp hbq hT (hpar s (List.mem_of_getElem? hkp))

/-- **The JOINED residual at the decided block itself** (track O50n; track O50o: proved from `MidGuardTest` and the
narrower `MidJoinedRest`, `midJoinedTest_of`).  `P` knows `r = 1 - d` before at level `k`, its end tests `r` with `Y`
on the side `d` before and `Y'` after, and `mid_src` lost the fact under the residual `MidJoined` at `P`: the edge is
excluded after, or `Y'` has a kid after. -/
def MidJoinedTest (bl bl' : Map Blob) (cp ge : Bool) (k : Nat) : Prop :=
  ∀ P bP b' r d Y Y', (∃ π, BPath bl' (P :: π) ∧ KeptPath (ExU bl' true cp ge) (P :: π)) →
    HoonMap.get bl P = some bP → HoonMap.get bl' P = some b' → TestSide true r d Y bP.fin →
    TestSide true r d Y' b'.fin → Src bl (ExN bl true cp ge k) true false cp P r (1 - d) →
    MidJoined bl true cp ge k P r (1 - d) →
    ExU bl' true cp ge P Y' ∨ KidAt bl' (ExU bl' true cp ge) true false cp Y'

/-- **OPEN (track O50o; track O50p: narrowed to the relay kid), kind SIMULATION LEMMA: the JOINED residual at the
decided block in `MidJoined`'s first case**, the COPY kid guarded at the relay `jo.there` (O50h's relay kid), for the
lost fact `r = 1 - d` (lost on `s0`, which `r` copies through `%mov`s).  The guard case (`ge`) is proved from the
STRUCTURAL FACT `MidGuardDom` (`midJoinedTest_of`).  Status: the relay kid is executed only inside O50m's runs. -/
def MidJoinedRest (bl bl' : Map Blob) (cp ge : Bool) (k : Nat) : Prop :=
  ∀ P bP b' r d Y Y' k0 L X bX s0 jo lo, (∃ π, BPath bl' (P :: π) ∧ KeptPath (ExU bl' true cp ge) (P :: π)) →
    HoonMap.get bl P = some bP → HoonMap.get bl' P = some b' → TestSide true r d Y bP.fin →
    TestSide true r d Y' b'.fin → Src bl (ExN bl true cp ge k) true false cp P r (1 - d) → k0 + 1 ≤ k →
    MovReg bl r s0 → KeptDom bl (ExN bl true cp ge k) L P → OnlyPred bl (ExN bl true cp ge (k0 + 1)) L X →
    Reach bl X → HoonMap.get bl X = some bX → TestSide false s0 (1 - d) L bX.fin → jo ∈ getJmps bX.fin →
    jo.there ≠ L → SskChain bl jo.there lo L →
    KidAt bl (ExN bl true cp ge k0) true false cp jo.there → (∃ c w, TestSide true c w jo.there bX.fin) →
    (∃ K, KidCopy bl (ExN bl true cp ge k0) true false cp K jo.there) →
    ExU bl' true cp ge P Y' ∨ KidAt bl' (ExU bl' true cp ge) true false cp Y'

/-- **OPEN (track O50n; O50m 3.4), kind SIMULATION LEMMA: the test at `P` joined by the pass.**  Two jumps of `P`
with different targets chain to the same `Y'`, and both have `SideBad` (so `P` knows both values, or a side is
guarded): the edge after is excluded, or `Y'` has a kid after.  Not executed apart (inside O50h's key step). -/
def MidTwinTest (bl bl' : Map Blob) (cp ge : Bool) (k : Nat) : Prop :=
  ∀ P bP b' j jo l lo Y', (∃ π, BPath bl' (P :: π) ∧ KeptPath (ExU bl' true cp ge) (P :: π)) →
    HoonMap.get bl P = some bP → HoonMap.get bl' P = some b' → (∃ j' ∈ getJmps b'.fin, j'.there = Y') →
    j ∈ getJmps bP.fin → jo ∈ getJmps bP.fin → jo.there ≠ j.there → SskChain bl j.there l Y' →
    SskChain bl jo.there lo Y' → ¬ KidAt bl (ExN bl true cp ge k) true false cp P →
    SideBad bl true cp ge k P bP j l → SideBad bl true cp ge k P bP jo lo →
    ExU bl' true cp ge P Y' ∨ KidAt bl' (ExU bl' true cp ge) true false cp Y'

/-- **OPEN (track O50n; O50h's (c), O50i 3.1), kind SIMULATION LEMMA: the COPY kid guarded at a relay.**  `SideBad`'s
second case at a test of `P` that the pass does not join (the same test side after): the edge after is excluded, or
`Y'` has a kid after. -/
def MidRelayTest (bl bl' : Map Blob) (cp ge : Bool) (k : Nat) : Prop :=
  ∀ P bP b' j l Y' c w, (∃ π, BPath bl' (P :: π) ∧ KeptPath (ExU bl' true cp ge) (P :: π)) →
    HoonMap.get bl P = some bP → HoonMap.get bl' P = some b' → j ∈ getJmps bP.fin → SskChain bl j.there l Y' →
    l ≠ [] → ¬ ExN bl true cp ge (k + 1) P j.there → KidAt bl (ExN bl true cp ge k) true false cp j.there →
    (∃ K, KidCopy bl (ExN bl true cp ge k) true false cp K j.there) → TestSide true c w j.there bP.fin →
    TestSide true c w Y' b'.fin → ¬ KidAt bl (ExN bl true cp ge k) true false cp P →
    ExU bl' true cp ge P Y' ∨ KidAt bl' (ExU bl' true cp ge) true false cp Y'

/-- **The COPY guard as an edge at the test block itself** (`SideBad`'s third case), at a test the pass does not
join: the edge after is excluded, or `Y'` has a kid after (proved from `MidCoreAfter`: `midGuardTest_of`). -/
def MidGuardTest (bl bl' : Map Blob) (cp ge : Bool) (k : Nat) : Prop :=
  ∀ P bP b' Y Y' r d, (∃ π, BPath bl' (P :: π) ∧ KeptPath (ExU bl' true cp ge) (P :: π)) →
    HoonMap.get bl P = some bP → HoonMap.get bl' P = some b' → TestSide true r d Y bP.fin →
    TestSide true r d Y' b'.fin → GuardEdge bl (ExN bl true cp ge k) true cp P Y →
    ExU bl' true cp ge P Y' ∨ KidAt bl' (ExU bl' true cp ge) true false cp Y'

/-- **The COPY core of a guard** (`GuardEdge`'s clauses after the test block's; track O50n): the kid `K`, its one kept
predecessor `q` whose test has `K` on its side `s = 1 - v`, the join `J ≠ 0` dominating `q` with `s` its parameter
`kp`, the value edges into `J` known `= v`, and the `~` edges' knower of `r = w`. -/
def GuardCore (bl : Map Blob) (ex : Nat → Nat → Prop) (cp : Bool) (K q : Nat) (bq : Blob) (s v J : Nat) (bJ : Blob)
    (kp r w : Nat) : Prop :=
  J ≠ 0 ∧ Reach bl q ∧ HoonMap.get bl q = some bq ∧ OnlyPred bl ex K q ∧ TestSide true s (1 - v) K bq.fin ∧
    Dom bl J q ∧ HoonMap.get bl J = some bJ ∧ bJ.par[kp]? = some s ∧
    (∀ E u, EdgeIn bl J kp E (some u) → ¬ ex E J → Src bl ex true false cp E u v) ∧
    Knows bl ex true false cp (fun E => EdgeIn bl J kp E none ∧ ¬ ex E J) r w

/-- **A core in use after** (track O50n): its kid `K` kept-dominates (level `k`) a block `T` that a kept path reaches
after, dominated by `J`, without a kid after.  Track O50t: `T` is no relay (`MidCoreAfter`'s one use has `T` the
guarded test block, `midGuardTest_of`), so it is in no chain out of `K` (`midCorePass_of`). -/
def CoreUsed (bl bl' : Map Blob) (cp ge : Bool) (k K J T : Nat) : Prop :=
  (∃ π, BPath bl' (T :: π) ∧ KeptPath (ExU bl' true cp ge) (T :: π)) ∧ KeptDom bl (ExN bl true cp ge k) K T ∧
    Dom bl J T ∧ ¬ KidAt bl' (ExU bl' true cp ge) true false cp T ∧ ¬ SskByp bl T

/-- **The COPY core of a guard goes over** (track O50n; O50m 3.1): the pass conditions (`J` not bypassable; at a kid
`K` that is no relay, no other side of `q` chained to `K`: track O50p, `MidCorePass`'s old clause `¬ SskByp K` is
false; track O50q, the rest asked at every kid; track O50r: no other side of `q` chains to any end `M` of `K`'s
chain, `K` itself at a kid that is no relay) and the core's knowledge after (the value edges into `J` after; the `~`
knower, when a `~` edge into `J` is kept after).  Proved from `MidCorePass` and `MidCoreRes` (`midCoreAfter_of`). -/
def MidCoreAfter (bl bl' : Map Blob) (cp ge : Bool) (k : Nat) : Prop :=
  ∀ K q bq s v J bJ kp r w T, GuardCore bl (ExN bl true cp ge k) cp K q bq s v J bJ kp r w →
    CoreUsed bl bl' cp ge k K J T →
    ¬ SskByp bl J ∧ (∀ lK M, SskChain bl K lK M → ∀ jo ∈ getJmps bq.fin, jo.there ≠ K → ∀ lo, ¬ SskChain bl jo.there lo M) ∧
    (∀ E u, EdgeIn bl' J kp E (some u) → ¬ ExU bl' true cp ge E J →
      Src bl' (ExU bl' true cp ge) true false cp E u v) ∧
    ((∃ E, EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J) →
      Knows bl' (ExU bl' true cp ge) true false cp (fun E => EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J) r w)

/-- **OPEN (track O50n; O50m 3.1), kind STRUCTURAL FACT OF THE PASS: a core in use is not joined.**  No other side of
`q` chains to `K` (the pass does not join `q`'s test at `K`).  Track O50o: `J` is no relay, proved
(`not_sskByp_tested`).  Track O50p: the clause `¬ SskByp K` was FALSE and is a hypothesis now (the relay kid is
`MidGuardRelay`): on O50j's witness steps 387 guard cores in use have an empty `%hop` kid (`scratch-2026-12-09/
track-o50p/P.lean` mode `KS`; by hand: the kid `100` hops to `32`, `T = 33`).  Executed: no core of a guard edge
has another side of `q` chained to its kid (0 of 9,485 on 8,456 maps, mode `K`; 0 at the 2,458 steps, mode `KS`).
Track O50r: generalized to every kid at the end `M` of its chain `lK` (at a kid that is no relay the chain is empty,
`M = K`: the old clause), which removes `MidGuardRelay`'s joined remainder.  Executed at the relay kids:
`scratch-2026-12-09/track-o50r/R2.lean` mode `GR` (O50j's 2,458 witness steps, 2,999 with the consumer variants):
of 387 guard cores with a relay kid at a test `P` live after, another side of `q` chains to the rewritten end `M` at
0.  The registered corpus has no guard-edge core (track O50q, aim 0). -/
def MidCorePass (bl bl' : Map Blob) (cp ge : Bool) (k : Nat) : Prop :=
  ∀ K q bq s v J bJ kp r w T, GuardCore bl (ExN bl true cp ge k) cp K q bq s v J bJ kp r w →
    CoreUsed bl bl' cp ge k K J T →
    ∀ lK M, SskChain bl K lK M → ∀ jo ∈ getJmps bq.fin, jo.there ≠ K → ∀ lo, ¬ SskChain bl jo.there lo M

/-- **`E` reaches `J` through a relay** (track O50n): a jump of `E` whose chain of bypassed blocks to `J` is not
empty (`+remove-empty-middle` then gives `E` an edge into `J` whose arguments pass through the relays). -/
def RelayInto (bl : Map Blob) (E J : Nat) : Prop :=
  ∃ bE j l, HoonMap.get bl E = some bE ∧ j ∈ getJmps bE.fin ∧ l ≠ [] ∧ SskChain bl j.there l J

/-- **OPEN (track O50n; aim 2), kind SIMULATION LEMMA: the residuals at the core's sources.**  At a core in use,
a value source `E` of `J` after (kept) has no JOINED residual (`MidJoined`) and does not reach `J` through a relay,
a kept `~` source after does not reach `J` through a relay, and the `~` knower before, when a `~` edge is kept after,
survives the pass when it is a relay (it dominates every kept `~` source after) and has no JOINED residual.  These are
the alternatives `mid_core_val` and `mid_core_sig` leave (the rest of the knowledge goes over by `mid_src`).  Track
M17: the knower's clause was `¬ SskByp bl D`, which `mid_core_sig` uses only for the domination after (`mid_dom`);
track M14 executed it as stated and it was false at a relay knower the pass keeps (476 failures on O50j's loop steps,
`MidKey` over the unions true there: `0: brn 0 -> 20, 21`, `20: hop [none] -> 30`, ..., `D = 20`, whose jump passes
an argument, so `+remove-empty-middle` does not bypass it).  Executed narrowed (`scratch-2026-12-09b/track-m17/
M17.lean`): 0 failures in 2,384 checks on O50j's loop middle steps (the knower's clause: 508 knowers, 476 of them
relays, every one dominating the kept `~` sources after); the registered corpus has no guard core in use (vacuous). -/
def MidCoreRes (bl bl' : Map Blob) (cp ge : Bool) (k : Nat) : Prop :=
  ∀ K q bq s v J bJ kp r w T, GuardCore bl (ExN bl true cp ge k) cp K q bq s v J bJ kp r w →
    CoreUsed bl bl' cp ge k K J T →
    (∀ E u, EdgeIn bl' J kp E (some u) → ¬ ExU bl' true cp ge E J →
      (∃ π, BPath bl' (E :: π) ∧ KeptPath (ExU bl' true cp ge) (E :: π)) →
      ¬ MidJoined bl true cp ge k E u v ∧ ¬ RelayInto bl E J) ∧
    (∀ E, EdgeIn bl' J kp E none → ¬ ExU bl' true cp ge E J → ¬ RelayInto bl E J) ∧
    (∀ D, (∀ E, EdgeIn bl J kp E none ∧ ¬ ExN bl true cp ge k E J → Dom bl D E) →
      Src bl (ExN bl true cp ge k) true false cp D r w →
      (∃ E, EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J) →
      (SskByp bl D → ∀ E, EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J → Dom bl' D E) ∧
        ¬ MidJoined bl true cp ge k D r w)

/-- **An edge into a join that is not bypassable lifts** (track O50n): an edge `E → J` after that `ex'` keeps, out of
a block a kept path reaches after, into `J` not `dead`, is the same edge before (the same arguments: `rj_stop`,
`rh_stop`) and the level `ex` keeps it, or `E` reaches `J` through a relay (the jump `+remove-empty-middle` rewrote,
or the kept lift of the key step). -/
theorem mid_edgeIn_kept (hM : MidBlocks fuel bl bl') {ex ex' : Nat → Nat → Prop} {dead : Nat → Prop}
    (hkey : MidKey bl bl' ex ex' dead) {J kp E : Nat} {a : Option Nat} (hJ : ¬ SskByp bl J) (hdJ : ¬ dead J)
    (hE : ∃ π, BPath bl' (E :: π) ∧ KeptPath ex' (E :: π)) (h : EdgeIn bl' J kp E a) (hn : ¬ ex' E J) :
    (EdgeIn bl J kp E a ∧ ¬ ex E J) ∨ RelayInto bl E J := by
  obtain ⟨bE', j', hRE', hbE', hj', he', harg⟩ := h
  obtain ⟨bE, f', hbE, hf, rfl⟩ := hM.back hbE'
  have hRE : Reach bl E := ssk_mid_reach hM hRE'
  obtain ⟨j0, hj0, l0, hl0, hstop, -⟩ := mid_jmp_side hf hj'
  by_cases hb0 : SskByp bl j0.there
  · refine Or.inr ⟨bE, j0, l0, hbE, hj0, fun h0 => hJ ?_, he' ▸ hl0⟩
    rw [← he', ← sskChain_nil hl0 h0]
    exact hb0
  have e := hstop hb0
  subst e
  obtain ⟨bE2, j, l, hbE2, hj, hl, hk⟩ := hkey E _ j' hE hbE' hj' (by rw [he']; exact hn) (by rw [he']; exact hdJ)
  rw [hbE] at hbE2
  cases hbE2
  cases l with
  | nil =>
    refine Or.inl ⟨⟨bE, _, hRE, hbE, hj0, he', harg⟩, ?_⟩
    have := (keptPath_cons.mp hk).1
    rw [he'] at this
    exact this
  | cons y l => exact Or.inr ⟨bE, j, y :: l, hbE, hj, List.cons_ne_nil _ _, he' ▸ hl⟩

/-- **OPEN (track O50n; aim 3), kind SIMULATION LEMMA: the residuals of `Src.copy` through the pass.**  At a COPY
decision at level `m` (its join `J ≠ 0` dominating a block `q` a kept path reaches after, every `~` edge into `J`
excluded before, a value edge `E0 → J` whose source knows its register `= v`, every kept value edge's source knows
its register `= v`): `J` is no relay, a source of an edge into `J` kept after does not reach `J` through a relay, and a
value source kept after has no JOINED residual for `= v`.  The alternatives `midSrcCopy_of` leaves; narrower than
`MidSrcCopy`.  Track M17: narrowed to the COPY decision (`MidSrcCopy`'s hypotheses, what its only user
`midSrcCopy_of` has; the JOINED clause at the decision's `v`): track M14 executed the old form (without the decision)
and it was false on real code (the registered corpus: 779 failures at 62 of 73 middle steps, all at a join with no
COPY decision).  Executed narrowed (`scratch-2026-12-09b/track-m17/M17.lean`): 0 failures in 2,316 checks on O50j's
1,817 loop middle steps; the registered corpus has no COPY decision (87 of 87 instances vacuous).  Still false at a
COPY decision whose join is a relay with a parameter (the control `relayPar`, a map without `RelayLive`). -/
def MidCopyRes (bl bl' : Map Blob) (cp ge : Bool) (m : Nat) : Prop :=
  ∀ q s v J k E0 u0 bJ, (∃ π, BPath bl' (q :: π) ∧ KeptPath (ExU bl' true cp ge) (q :: π)) → J ≠ 0 → Dom bl J q →
    HoonMap.get bl J = some bJ → bJ.par[k]? = some s → (∀ E, EdgeIn bl J k E none → ExN bl true cp ge m E J) →
    EdgeIn bl J k E0 (some u0) → Src bl (ExN bl true cp ge m) true false cp E0 u0 v →
    (∀ E u, EdgeIn bl J k E (some u) → ¬ ExN bl true cp ge m E J → Src bl (ExN bl true cp ge m) true false cp E u v) →
    ¬ SskByp bl J ∧
    (∀ E a, EdgeIn bl' J k E a → ¬ ExU bl' true cp ge E J →
      (∃ π, BPath bl' (E :: π) ∧ KeptPath (ExU bl' true cp ge) (E :: π)) → ¬ RelayInto bl E J) ∧
    (∀ E u, EdgeIn bl' J k E (some u) → ¬ ExU bl' true cp ge E J →
      (∃ π, BPath bl' (E :: π) ∧ KeptPath (ExU bl' true cp ge) (E :: π)) → ¬ MidJoined bl true cp ge m E u v)

/-- **`MidSrcCopy` from its residuals** (track O50n, aim 3): `Src.copy` goes over at a join that is no relay.  `J`
dominates `q` after (`mid_dom`; if `J` is dead after, so is `q`); every edge into `J` kept after lifts to one kept
before (`mid_edgeIn_kept`), so the `~` ones are excluded after and the value ones know `= v` after (the transport at
the value sources, `MidSrcCopy`'s own hypothesis); and the kept path to `q` after enters `J` by a kept edge
(`keptPath_into`), a value edge, whose source is the decision's `E0` after. -/
theorem midSrcCopy_of (hM : MidBlocks fuel bl bl') (ha : Acyclic bl') {cp ge : Bool} (hcp : cp = true) {m : Nat}
    (hkey : MidKey bl bl' (ExN bl true cp ge m) (ExU bl' true cp ge) (KidAt bl' (ExU bl' true cp ge) true false cp))
    (hR : MidCopyRes bl bl' cp ge m) : MidSrcCopy bl bl' cp ge m := by
  intro q s v J k E0 u0 bJ hq hJ0 hJq hbJ hpar hnone hE0 hs0 hval _ ihall
  obtain ⟨hJb, hrel, hjn⟩ := hR q s v J k E0 u0 bJ hq hJ0 hJq hbJ hpar hnone hE0 hs0 hval
  have hJq' : Dom bl' J q := mid_dom hM hJq hJb
  by_cases hdJ : KidAt bl' (ExU bl' true cp ge) true false cp J
  · exact Or.inr (Or.inl (kidAt_dom hdJ (dom_kept hJq')))
  have hkE : ∀ E a, EdgeIn bl' J k E a → ¬ ExU bl' true cp ge E J →
      ∃ π, BPath bl' (E :: π) ∧ KeptPath (ExU bl' true cp ge) (E :: π) := fun E a h hn =>
    Classical.byContradiction fun hE => by
      obtain ⟨_, _, hRE', _⟩ := h
      exact hn (exU_of_noKept ha hRE' hE)
  have hlift : ∀ E a, EdgeIn bl' J k E a → ¬ ExU bl' true cp ge E J →
      EdgeIn bl J k E a ∧ ¬ ExN bl true cp ge m E J := fun E a h hn =>
    (mid_edgeIn_kept hM hkey hJb hdJ (hkE E a h hn) h hn).resolve_right (hrel E a h hn (hkE E a h hn))
  have hnone' : ∀ E, EdgeIn bl' J k E none → ExU bl' true cp ge E J := fun E h =>
    Classical.byContradiction fun hn => (hlift E none h hn).2 (hnone E (hlift E none h hn).1)
  have hval' : ∀ E u, EdgeIn bl' J k E (some u) → ¬ ExU bl' true cp ge E J →
      Src bl' (ExU bl' true cp ge) true false cp E u v := fun E u h hn => by
    obtain ⟨h0, hk0⟩ := hlift E (some u) h hn
    rcases ihall E u h0 hk0 (hkE E _ h hn) with h1 | h1 | h1
    · exact h1
    · exact absurd (exU_kid h1) hn
    · exact absurd h1 (hjn E u h hn (hkE E _ h hn))
  obtain ⟨-, hJ⟩ := hM J
  obtain ⟨fJ, -, hbJ'⟩ := hJ bJ hbJ
  obtain ⟨π, hπ, hkπ⟩ := hq
  obtain ⟨p, bp, jp, ⟨πp, hπp, -⟩, hbp, hjp, hjpJ, hnp⟩ := keptPath_into hπ hkπ J (hJq' π hπ) hJ0
  have hRp : Reach bl' p := ssk_bpath_reach hπp p List.mem_cons_self
  cases ha' : (jp.args[k]?).join with
  | none => exact absurd (hnone' p ⟨bp, jp, hRp, hbp, hjp, hjpJ, ha'⟩) hnp
  | some u =>
    have hEp : EdgeIn bl' J k p (some u) := ⟨bp, jp, hRp, hbp, hjp, hjpJ, ha'⟩
    exact Or.inl (Src.copy (bJ := { bJ with fin := fJ }) hcp hJ0 hJq' hbJ' hpar hnone' hEp (hval' p u hEp hnp) hval')

/-- `MidSrcCopy` at every level up to `k` from `MidCopyRes` (track O50o; O50n 7.3: `midSrcCopy_of` at each level). -/
theorem midSrcCopy_all (hM : MidBlocks fuel bl bl') (ha : Acyclic bl') {cp ge : Bool} (hcp : cp = true) {k : Nat}
    (hkey : ∀ j ≤ k, MidKey bl bl' (ExN bl true cp ge j) (ExU bl' true cp ge)
      (KidAt bl' (ExU bl' true cp ge) true false cp))
    (hC : ∀ j ≤ k, MidCopyRes bl bl' cp ge j) : ∀ j ≤ k, MidSrcCopy bl bl' cp ge j :=
  fun j hj => midSrcCopy_of hM ha hcp (hkey j hj) (hC j hj)

/-- **The value edges into the core's join go over** (track O50n, aim 2): a value edge into `J` (not bypassable, not
dead after) that the union after keeps leaves a block that knows its register `= v` after, or that block (a kept path
reaches it after) has the JOINED residual, or reaches `J` through a relay.  `mid_edgeIn_kept`, then `mid_src` at the
source. -/
theorem mid_core_val (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) (ha : Acyclic bl') {cp ge : Bool}
    (hcp : cp = true) {k : Nat}
    (hkey : ∀ j ≤ k, MidKey bl bl' (ExN bl true cp ge j) (ExU bl' true cp ge)
      (KidAt bl' (ExU bl' true cp ge) true false cp))
    (hKT : ∀ j < k, ∀ G, (∃ π, BPath bl' (G :: π) ∧ KeptPath (ExU bl' true cp ge) (G :: π)) →
      KidAt bl (ExN bl true cp ge j) true false cp G → KidAt bl' (ExU bl' true cp ge) true false cp G)
    (hB : ∀ j ≤ k, MidSrcByp bl bl' cp ge j) (hC : ∀ j ≤ k, MidCopyRes bl bl' cp ge j)
    (hNA : NoLti bl ∧ Compiler.ArityOK bl) (hRS : MidRelayStop fuel bl bl' cp ge)
    {J kp v : Nat} (hJ : ¬ SskByp bl J) (hdJ : ¬ KidAt bl' (ExU bl' true cp ge) true false cp J)
    (hval : ∀ E u, EdgeIn bl J kp E (some u) → ¬ ExN bl true cp ge k E J →
      Src bl (ExN bl true cp ge k) true false cp E u v)
    {E u : Nat} (h : EdgeIn bl' J kp E (some u)) (hn : ¬ ExU bl' true cp ge E J) :
    Src bl' (ExU bl' true cp ge) true false cp E u v ∨
      ((∃ π, BPath bl' (E :: π) ∧ KeptPath (ExU bl' true cp ge) (E :: π)) ∧
        (MidJoined bl true cp ge k E u v ∨ RelayInto bl E J)) := by
  have hE : ∃ π, BPath bl' (E :: π) ∧ KeptPath (ExU bl' true cp ge) (E :: π) :=
    Classical.byContradiction fun hE => by
      obtain ⟨_, _, hRE', _⟩ := h
      exact hn (exU_of_noKept ha hRE' hE)
  rcases mid_edgeIn_kept hM (hkey k (Nat.le_refl k)) hJ hdJ hE h hn with ⟨h0, hk0⟩ | hr
  · rcases mid_src hM hA ha hcp hkey hKT hB (midSrcCopy_all hM ha hcp hkey hC) hNA hRS (hval E u h0 hk0) hE with h1 | h1 | h1
    · exact Or.inl h1
    · exact absurd (exU_kid h1) hn
    · exact Or.inr ⟨hE, Or.inl h1⟩
  · exact Or.inr ⟨hE, Or.inr hr⟩

/-- **The `~` knower of the core goes over** (track O50n, aim 2): when a `~` edge into `J` is kept after, the knower
`D` before (it dominates every kept `~` source) knows `r = w` after and dominates the kept `~` sources after; or a
kept `~` source after reaches `J` through a relay; or `D` is a relay that does not dominate the kept `~` sources
after (track M17: was any relay), or has the JOINED residual.  Each kept `~` source after lifts (`mid_edgeIn_kept`),
so `D` dominates it before, and after when `D` is no relay (`mid_dom`); a kept path reaches `D` after, so `mid_src` at
`D` (a kid after at `D` would kill the kept source). -/
theorem mid_core_sig (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) (ha : Acyclic bl') {cp ge : Bool}
    (hcp : cp = true) {k : Nat}
    (hkey : ∀ j ≤ k, MidKey bl bl' (ExN bl true cp ge j) (ExU bl' true cp ge)
      (KidAt bl' (ExU bl' true cp ge) true false cp))
    (hKT : ∀ j < k, ∀ G, (∃ π, BPath bl' (G :: π) ∧ KeptPath (ExU bl' true cp ge) (G :: π)) →
      KidAt bl (ExN bl true cp ge j) true false cp G → KidAt bl' (ExU bl' true cp ge) true false cp G)
    (hB : ∀ j ≤ k, MidSrcByp bl bl' cp ge j) (hC : ∀ j ≤ k, MidCopyRes bl bl' cp ge j)
    (hNA : NoLti bl ∧ Compiler.ArityOK bl) (hRS : MidRelayStop fuel bl bl' cp ge)
    {J kp r w : Nat} (hJ : ¬ SskByp bl J) (hdJ : ¬ KidAt bl' (ExU bl' true cp ge) true false cp J)
    (hsig : Knows bl (ExN bl true cp ge k) true false cp
      (fun E => EdgeIn bl J kp E none ∧ ¬ ExN bl true cp ge k E J) r w)
    (hs : ∃ E, EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J) :
    Knows bl' (ExU bl' true cp ge) true false cp (fun E => EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J) r w ∨
      (∃ E, EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J ∧ RelayInto bl E J) ∨
      ∃ D, (∀ E, EdgeIn bl J kp E none ∧ ¬ ExN bl true cp ge k E J → Dom bl D E) ∧
        Src bl (ExN bl true cp ge k) true false cp D r w ∧
        ((SskByp bl D ∧ ¬ ∀ E, EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J → Dom bl' D E) ∨
          MidJoined bl true cp ge k D r w) := by
  obtain ⟨D, hDE, hD⟩ : ∃ D, (∀ E, EdgeIn bl J kp E none ∧ ¬ ExN bl true cp ge k E J → Dom bl D E) ∧
      Src bl (ExN bl true cp ge k) true false cp D r w := hsig
  by_cases hr : ∃ E, EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J ∧ RelayInto bl E J
  · exact Or.inr (Or.inl hr)
  have hkE : ∀ E, EdgeIn bl' J kp E none → ¬ ExU bl' true cp ge E J →
      ∃ π, BPath bl' (E :: π) ∧ KeptPath (ExU bl' true cp ge) (E :: π) := fun E h hn =>
    Classical.byContradiction fun hE => by
      obtain ⟨_, _, hRE', _⟩ := h
      exact hn (exU_of_noKept ha hRE' hE)
  have hlift : ∀ E, EdgeIn bl' J kp E none → ¬ ExU bl' true cp ge E J →
      EdgeIn bl J kp E none ∧ ¬ ExN bl true cp ge k E J := fun E h hn =>
    (mid_edgeIn_kept hM (hkey k (Nat.le_refl k)) hJ hdJ (hkE E h hn) h hn).resolve_right
      fun hr' => hr ⟨E, h, hn, hr'⟩
  by_cases hDom : ∀ E, EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J → Dom bl' D E
  case neg =>
    exact Or.inr (Or.inr ⟨D, hDE, hD, Or.inl ⟨Classical.byContradiction fun hDb =>
      hDom fun E ⟨h, hn⟩ => mid_dom hM (hDE E (hlift E h hn)) hDb, hDom⟩⟩)
  obtain ⟨E0, h0, hn0⟩ := hs
  obtain ⟨π, hπ, hkπ⟩ := hkE E0 h0 hn0
  have hDk := keptPath_at hπ hkπ D (hDom E0 ⟨h0, hn0⟩ π hπ)
  rcases mid_src hM hA ha hcp hkey hKT hB (midSrcCopy_all hM ha hcp hkey hC) hNA hRS hD hDk with h1 | h1 | h1
  · exact Or.inl ⟨D, hDom, h1⟩
  · exact (hn0 (exU_kid (kidAt_dom h1 (dom_kept (hDom E0 ⟨h0, hn0⟩))))).elim
  · exact Or.inr (Or.inr ⟨D, hDE, hD, Or.inr h1⟩)

/-- **`MidCoreAfter` from the pass conditions and the sources' residuals** (track O50n, aim 2): the knowledge after by
`mid_core_val` and `mid_core_sig` (`J` is not dead after: it dominates `T` after, `mid_dom`), their residual
alternatives excluded by `MidCoreRes`. -/
theorem midCoreAfter_of (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) (ha : Acyclic bl') {cp ge : Bool}
    (hcp : cp = true) {k : Nat}
    (hkey : ∀ j ≤ k, MidKey bl bl' (ExN bl true cp ge j) (ExU bl' true cp ge)
      (KidAt bl' (ExU bl' true cp ge) true false cp))
    (hKT : ∀ j < k, ∀ G, (∃ π, BPath bl' (G :: π) ∧ KeptPath (ExU bl' true cp ge) (G :: π)) →
      KidAt bl (ExN bl true cp ge j) true false cp G → KidAt bl' (ExU bl' true cp ge) true false cp G)
    (hB : ∀ j ≤ k, MidSrcByp bl bl' cp ge j) (hC : ∀ j ≤ k, MidCopyRes bl bl' cp ge j)
    (hNA : NoLti bl ∧ Compiler.ArityOK bl) (hRS : MidRelayStop fuel bl bl' cp ge)
    (hP : MidCorePass bl bl' cp ge k) (hR : MidCoreRes bl bl' cp ge k) : MidCoreAfter bl bl' cp ge k := by
  intro K q bq s v J bJ kp r w T hc hu
  have hnj := hP K q bq s v J bJ kp r w T hc hu
  obtain ⟨hr1, hr2, hr3⟩ := hR K q bq s v J bJ kp r w T hc hu
  obtain ⟨-, -, hbq, -, hcut, -, hbJ, hkp, hval, hsig⟩ := hc
  have hJb : ¬ SskByp bl J := not_sskByp_tested hbJ hkp hbq hcut
  obtain ⟨-, -, hJT, hdT, -⟩ := hu
  have hdJ : ¬ KidAt bl' (ExU bl' true cp ge) true false cp J :=
    fun h => hdT (kidAt_dom h (dom_kept (mid_dom hM hJT hJb)))
  refine ⟨hJb, hnj, fun E u h hn => ?_, fun hs => ?_⟩
  · rcases mid_core_val hM hA ha hcp hkey hKT hB hC hNA hRS hJb hdJ hval h hn with h1 | ⟨hE, h1 | h1⟩
    · exact h1
    · exact absurd h1 (hr1 E u h hn hE).1
    · exact absurd h1 (hr1 E u h hn hE).2
  · rcases mid_core_sig hM hA ha hcp hkey hKT hB hC hNA hRS hJb hdJ hsig hs with h1 | ⟨E, h, hn, h1⟩ | ⟨D, hDE, hD, h1 | h1⟩
    · exact h1
    · exact absurd h1 (hr2 E h hn)
    · exact absurd ((hr3 D hDE hD hs).1 h1.1) h1.2
    · exact absurd h1 (hr3 D hDE hD hs).2

/-- **PROVED from `MidRelayStop` (track O50s, `midGuardRelay_of`; OPEN in tracks O50p-O50r, narrowed), kind SIMULATION
LEMMA: the COPY guard as an edge at the test
block, with a RELAY kid whose chain ends at a relay.**  The guard `P → Y` before at level `k` whose core's kid `K` is a
relay (an empty `%hop` block): the pass rewrites `q`'s jump along `K`'s chain `lK` to its end `M`, `q`'s side after
(`mid_test`), and `mid_guardEdge` makes `P → Y'` a guard edge after with the kid `M` unless `M` is a relay (asked
here: `+remove-empty-middle` stops at a relay whose `%hop` has arguments).  Then the edge after is excluded, or `Y'`
has a kid after.  (Track O50q: a relay of `lK` reachable after needs a map without `NoLti` or the arity,
`clean_unreach`; track O50r: `midGuardTest_of` takes both, and `q`'s test joined at `M` is excluded by `MidCorePass`
at the chain end, so only the relay end is left.)  Executed only inside the `MidKeeps` checks (O50j's witness steps,
0 LOST).  TESTED (track O50r, `scratch-2026-12-09/track-o50r/R2.lean` mode `GR`, O50j's 2,458 witness steps with
their consumer variants, 2,999 steps): of 387 guard cores with a relay kid at a test `P` live after, the rewritten end
`M` is a relay at 0 (and `M = K` at 0: the rewrite always passes the kid), so the case has no instance there; the
registered corpus has no guard-edge core at all (track O50q, aim 0). -/
def MidGuardRelay (bl bl' : Map Blob) (cp ge : Bool) (k : Nat) : Prop :=
  ∀ P bP b' Y Y' r d K q bq s v J bJ kp bq' M lK, (∃ π, BPath bl' (P :: π) ∧ KeptPath (ExU bl' true cp ge) (P :: π)) →
    HoonMap.get bl P = some bP → HoonMap.get bl' P = some b' → TestSide true r d Y bP.fin →
    TestSide true r d Y' b'.fin → KeptDom bl (ExN bl true cp ge k) K P →
    GuardCore bl (ExN bl true cp ge k) cp K q bq s v J bJ kp r (1 - d) → Dom bl J P → SskByp bl K →
    ¬ KidAt bl' (ExU bl' true cp ge) true false cp P → HoonMap.get bl' q = some bq' → SskChain bl K lK M →
    TestSide true s (1 - v) M bq'.fin → SskByp bl M →
    ExU bl' true cp ge P Y' ∨ KidAt bl' (ExU bl' true cp ge) true false cp Y'

/-- **A test side after is the rewrite of the side's jump, at the same position** (track O50s; `mid_test_rw`'s
first case when the side after is known): the jump `j` to the side `L` of a test before is rewritten
(`rewriteJump`) to the jump `j'` whose target is the test's side `s = v` after. -/
theorem mid_test_at {f f' : Termin} (h : middleFin bl (readersOf bl) fuel f = some f') {all all' : Bool}
    {s v L L' : Nat} (hT : TestSide all s v L f) (hT' : TestSide all' s v L' f') :
    ∃ j j', j ∈ getJmps f ∧ j.there = L ∧ rewriteJump bl fuel j = some j' ∧ j'.there = L' := by
  cases f with
  | brn s0 z o =>
    simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    obtain ⟨-, hT⟩ := hT
    obtain ⟨-, hT'⟩ := hT'
    rcases hT with ⟨hv, hz0, -⟩ | ⟨hv, ho0, -⟩
    · exact ⟨z, z', by simp [getJmps], hz0, hz, by rcases hT' with ⟨-, h1, -⟩ | ⟨h1, -⟩ <;> omega⟩
    · exact ⟨o, o', by simp [getJmps], ho0, ho, by rcases hT' with ⟨h1, -⟩ | ⟨-, h1, -⟩ <;> omega⟩
  | brz s0 z o =>
    simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    obtain ⟨-, hT⟩ := hT
    obtain ⟨-, hT'⟩ := hT'
    rcases hT with ⟨hv, hz0, -⟩ | ⟨-, hv, ho0, -⟩
    · exact ⟨z, z', by simp [getJmps], hz0, hz, by rcases hT' with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> omega⟩
    · exact ⟨o, o', by simp [getJmps], ho0, ho, by rcases hT' with ⟨h1, -⟩ | ⟨-, -, h1, -⟩ <;> omega⟩
  | _ => simp [TestSide] at hT

/-- **`MidGuardRelay` from `MidRelayStop`** (track O50s; O50r 7.1): at the guard core's RELAY kid `K`, `q`'s jump into
`K` is rewritten to `q`'s side `M` after (`mid_test_at`), a relay (the case `MidGuardRelay` asks).  `K` kept-dominates
`P` (the guard's clause), so the end `M` of its chain does (`sskChain_keptDom`; `P` ends in a test, so it is in no
chain of relays and is not `M`), and `P` is reached before by a kept path of the level (`mid_keptLift`: a kept path
to `P` after, `P` without a kid after); `MidRelayStop` at `q`, `P` and the level forbids that.  So the case has no
instance (as tested: 0 of 387 relay-kid guard cores, O50r). -/
theorem midGuardRelay_of (hM : MidBlocks fuel bl bl') {cp ge : Bool} {k : Nat}
    (hkey : MidKey bl bl' (ExN bl true cp ge k) (ExU bl' true cp ge) (KidAt bl' (ExU bl' true cp ge) true false cp))
    (hRS : MidRelayStop fuel bl bl' cp ge) : MidGuardRelay bl bl' cp ge k := by
  intro P bP b' Y Y' r d K q bq s v J bJ kp bq' M lK hP hbP _ hT _ hKP hG _ hKb hdP hbq' hlK hTM hMb
  exfalso
  obtain ⟨-, hRq, hbq, -, hcut, -⟩ := hG
  obtain ⟨fq, hfq, hbq''⟩ := (hM q).2 bq hbq
  rw [hbq''] at hbq'
  cases hbq'
  obtain ⟨j, j', hj, hjK, hrw, hjM⟩ := mid_test_at hfq hcut hTM
  have hRP' : Reach bl' P := by
    obtain ⟨π, hπ, -⟩ := hP
    exact ssk_bpath_reach hπ P List.mem_cons_self
  -- `P` ends in a test, so it is no relay: not `M`, not in `K`'s chain
  have hPh : ∀ x, SskByp bl x → P ≠ x := by
    rintro x ⟨bx, t, hx, -, ht, -⟩ rfl
    rw [hbP] at hx
    cases hx
    rw [ht] at hT
    simp [TestSide] at hT
  have hPl : P ∉ lK := fun h => hPh P (ssk_chain_byp hlK P h) rfl
  obtain ⟨π0, hπ0, hk0⟩ := hP
  obtain ⟨π, hπ, hk, -⟩ := mid_keptLift hM (fun _ _ h => exU_kid h) hkey hπ0 P π0 rfl hk0 hdP
  have hMd : KeptDom bl (ExN bl true cp ge k) j'.there P := by rw [hjM]; exact sskChain_keptDom hlK hPl hKP
  exact hRS q bq s (1 - v) j j' P k hRq hbq hj (by rw [hjK]; exact hcut) (by rw [hjK]; exact hKb) hrw
    (by rw [hjM]; exact hMb) (by rw [hjM]; exact hPh M hMb) hRP' ⟨π, hπ, hk⟩ hMd

/-- **`MidGuardTest` from the COPY core's passage** (track O50n): `mid_guardEdge` at `T = P`, whose `Dom J P` and
kept domination by `K` are the guard's own clauses; the guarded register and side are the test's after
(`kr_side_reg`, `kc_side_eq`).  Track O50q: `mid_guardEdge` at the kid's chain end; its remainder is empty at a kid
that is no relay (`guardRem_not`, `MidCorePass`'s clause) and is the open `MidGuardRelay` at a relay kid.  Track O50r:
`NoLti` and the arity (`Compiler.MidKeeps` asks both) remove the remainder's reachable chain relay, and `MidCorePass`
at the chain end (through `MidCoreAfter`) its joined case, so `MidGuardRelay` asks a relay end only. -/
theorem midGuardTest_of (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) (ha : Acyclic bl') {cp ge : Bool}
    (hge : ge = true) {k : Nat}
    (hkey : MidKey bl bl' (ExN bl true cp ge k) (ExU bl' true cp ge) (KidAt bl' (ExU bl' true cp ge) true false cp))
    (hC : MidCoreAfter bl bl' cp ge k) (hRS : MidRelayStop fuel bl bl' cp ge) (hNA : NoLti bl ∧ Compiler.ArityOK bl) :
    MidGuardTest bl bl' cp ge k := by
  intro P bP b' Y Y' r d hP hbP hb hT hT' hG
  by_cases hdP : KidAt bl' (ExU bl' true cp ge) true false cp P
  · exact Or.inl (exU_kid hdP)
  obtain ⟨bP0, r0, d0, K, q, bq, s, v, J, bJ, kp, -, hbP0, hT0, hKP, hJ0, hRq, hbq, hO, hcut, hdJ, hJP, hbJ, hkp,
    hval, hsig⟩ := hG
  rw [hbP] at hbP0
  cases hbP0
  have e1 : r0 = r := kr_side_reg hT0 hT
  have e2 : d0 = d := kc_side_eq hT0 hT
  subst e1 e2
  obtain ⟨hJb, hnj, hval', hsig'⟩ :=
    hC K q bq s v J bJ kp _ _ P ⟨hJ0, hRq, hbq, hO, hcut, hdJ, hbJ, hkp, hval, hsig⟩ ⟨hP, hKP, hJP, hdP, by
      rintro ⟨bx, t, hx, -, ht, -⟩
      rw [hbP] at hx
      cases hx
      rw [ht] at hT
      simp [TestSide] at hT⟩
  rcases mid_guardEdge hM hA ha hge hkey hJ0 hRq hbq hO hcut hdJ hbJ hkp hJb hP hb hT' hKP hJP hval' hsig' with
    h | ⟨bq', M, lK, hbq', hlK, hTM, hrem⟩
  · exact Or.inl h
  -- the joined remainder is `MidCorePass`'s clause at the chain end, the reachable chain relay needs `NoLti` and the arity
  have hnjM : ∀ jo ∈ getJmps bq.fin, jo.there ≠ K → ∀ lo, ¬ SskChain bl jo.there lo M := hnj lK M hlK
  have hMr : SskByp bl M :=
    hrem.resolve_right fun h => h.elim (·.2 hNA) fun ⟨jo, hjo, hne, lo, hlo⟩ => hnjM jo hjo hne lo hlo
  by_cases hKb : SskByp bl K
  · exact midGuardRelay_of hM hkey hRS P bP b' Y Y' _ _ K q bq s v J bJ kp bq' M lK hP hbP hb hT hT' hKP
      ⟨hJ0, hRq, hbq, hO, hcut, hdJ, hbJ, hkp, hval, hsig⟩ hJP hKb hdP hbq' hlK
      (hTM.resolve_right fun ⟨jo, hjo, hne, lo, hlo⟩ => hnjM jo hjo hne lo hlo) hMr
  · exact absurd hrem (guardRem_not hKb hlK (hnj [] K (SskChain.refl K)))

/-- **OPEN (track O50p; O50o 7.1), kind STRUCTURAL FACT OF THE INPUT: the residual's guard reaches the decided
block.**  At `MidJoined`'s guard case at `P` (`ge`: the edge `X → jo.there` a COPY guard as an edge at level `k0`, with
the core `K q J` of the register `s0` that `X` tests), when `P` tests `r` (which copies `s0` through `%mov`s) with
`Y` on its side `d` and knows `r = 1 - d` before: the register is `s0` itself, and the guard's join `J` (which
dominates `X`) dominates `P` too.  `MidJoined` gives only that `L` dominates `P` over the KEPT edges (a path into `P`
can avoid `L`, so `J`, through an excluded edge; `GuardEdge` keeps full `Dom`, O50o's 42 verdicts).  Status: every
lost fact on `s0` itself (O50m's FACT mode, 110 of 110); the guard's join dominates the consumer before
(`scratch-2026-12-09/track-o50o/O.lean` mode `J`: 86 of 86 on H, 190 of 190 on E). -/
def MidGuardDom (bl bl' : Map Blob) (cp ge : Bool) (k : Nat) : Prop :=
  ∀ P bP r d Y k0 L X bX s0 jo lo K q bq s v J bJ kp,
    (∃ π, BPath bl' (P :: π) ∧ KeptPath (ExU bl' true cp ge) (P :: π)) → HoonMap.get bl P = some bP →
    TestSide true r d Y bP.fin → Src bl (ExN bl true cp ge k) true false cp P r (1 - d) → k0 + 1 ≤ k →
    MovReg bl r s0 → KeptDom bl (ExN bl true cp ge k) L P → OnlyPred bl (ExN bl true cp ge (k0 + 1)) L X →
    Reach bl X → HoonMap.get bl X = some bX → TestSide false s0 (1 - d) L bX.fin → jo ∈ getJmps bX.fin →
    jo.there ≠ L → SskChain bl jo.there lo L → ge = true → TestSide true s0 d jo.there bX.fin →
    KeptDom bl (ExN bl true cp ge k0) K X → GuardCore bl (ExN bl true cp ge k0) cp K q bq s v J bJ kp s0 (1 - d) →
    Dom bl J X → s0 = r ∧ Dom bl J P

/-- **The residual's guard is a guard edge at the decided block** (track O50o; track O50p: the core returned): at
`MidJoined`'s guard case, the guard `X → jo.there` (level `k0`) has a core `K q J` on the register `s0` that `X`
tests, with `J` dominating `X`, such that, if `P` tests `s0` itself and `J` dominates `P`, `P`'s test with `Y` on its
side `d` is a COPY guard as an edge at level `k ≥ k0 + 1` (the same core, lifted: `K` kept-dominates `X`, `X` is
`L`'s one kept predecessor, `L` kept-dominates `P`; the guarded side is `d`, `kr_side_reg`, `testSide_other`). -/
theorem midJoined_guardEdge_at (hA : Acyclic bl) {cp ge : Bool} {k k0 L X P Y r s0 d : Nat} {bX bP : Blob}
    {jo : Jmp} (hk0 : k0 + 1 ≤ k) (hLP : KeptDom bl (ExN bl true cp ge k) L P)
    (hO : OnlyPred bl (ExN bl true cp ge (k0 + 1)) L X) (hRX : Reach bl X) (hbX : HoonMap.get bl X = some bX)
    (hTX : TestSide false s0 (1 - d) L bX.fin) (hne : jo.there ≠ L) (hRP : Reach bl P)
    (hbP : HoonMap.get bl P = some bP) (hT : TestSide true r d Y bP.fin)
    (hG : GuardEdge bl (ExN bl true cp ge k0) true cp X jo.there) :
    ∃ K q bq s v J bJ kp, TestSide true s0 d jo.there bX.fin ∧ KeptDom bl (ExN bl true cp ge k0) K X ∧
      GuardCore bl (ExN bl true cp ge k0) cp K q bq s v J bJ kp s0 (1 - d) ∧ Dom bl J X ∧
      (s0 = r → Dom bl J P → GuardEdge bl (ExN bl true cp ge k) true cp P Y) := by
  obtain ⟨bX0, rg, dg, K, q, bq, s, v, J, bJ, kp, -, hbX0, hTg, hKX, hJ0, hRq, hbq, hOq, hcut, hdJq, hdJX, hbJ, hkp,
    hval, hkn⟩ := hG
  rw [hbX] at hbX0
  cases hbX0
  have e1 : s0 = rg := kr_side_reg hTX hTg
  have e2 := testSide_other hTX hTg hne
  have hd : d ≤ 1 := kg_side_le hT
  have e3 : dg = d := by omega
  subst e1 e3
  have hL0 : L ≠ 0 := by
    obtain ⟨ρ, hρ⟩ := hA
    obtain ⟨⟨jL, hjL, heL⟩, -⟩ := kg_side_jmp hTX
    exact kc_ne_zero hρ hRX hbX hjL heL
  have hXL : KeptDom bl (ExN bl true cp ge k) X L :=
    keptDom_mono (fun _ _ _ h => kc_exN_le hk0 h) (keptDom_of_only hO hL0)
  have hex : ∀ a b, REdge bl a b → ExN bl true cp ge k0 a b → ExN bl true cp ge k a b :=
    fun _ _ _ h => kc_exN_le (by omega) h
  have hp : false = true → false = true ∧ ParKept bl (ExN bl true cp ge k0) (ExN bl true cp ge k) :=
    fun h => absurd h Bool.false_ne_true
  refine ⟨K, q, bq, s, v, J, bJ, kp, hTg, hKX, ⟨hJ0, hRq, hbq, hOq, hcut, hdJq, hbJ, hkp, hval, hkn⟩, hdJX,
    fun e hJP => ?_⟩
  subst e
  exact ⟨bP, s0, dg, K, q, bq, s, v, J, bJ, kp, hRP, hbP, hT,
    keptDom_trans (keptDom_mono hex hKX) (keptDom_trans hXL hLP), hJ0, hRq, hbq, onlyPred_mono hex hOq, hcut, hdJq,
    hJP, hbJ, hkp, fun E u hE hn => src_mono hex id hp id (hval E u hE fun h' => hn (hex _ _ (edgeIn_redge hE) h')),
    knows_mono hex id hp id (fun E hE => ⟨hE.1, fun h' => hE.2 (hex _ _ (edgeIn_redge hE.1) h')⟩) hkn⟩

/-- **`MidJoinedTest` from the guard at `P`, `MidGuardDom` and the relay kid** (track O50o, aim 1; track O50p: the
guard case closed): at `MidJoined`'s guard case, `MidGuardDom` gives that `P` tests the lost register itself and the
guard's join dominates `P`, so `P → Y` is a COPY guard as an edge at level `k` (`midJoined_guardEdge_at`), and
`MidGuardTest` (proved from the guard core's passage, `midGuardTest_of`) applies; the relay kid is `MidJoinedRest`. -/
theorem midJoinedTest_of (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) {cp ge : Bool} {k : Nat}
    (hG : MidGuardTest bl bl' cp ge k) (hD : MidGuardDom bl bl' cp ge k) (hR : MidJoinedRest bl bl' cp ge k) :
    MidJoinedTest bl bl' cp ge k := by
  intro P bP b' r d Y Y' hπ hbP hb hT hT' hs hMJ
  obtain ⟨k0, L, X, bX, s0, jo, lo, hk0, hmv, hLP, hO, hRX, hbX, hTX, hjo, hne, hlo, hcase⟩ := hMJ
  rcases hcase with ⟨hK, hc, hKc⟩ | ⟨hge, hGX⟩
  · exact hR P bP b' r d Y Y' k0 L X bX s0 jo lo hπ hbP hb hT hT' hs hk0 hmv hLP hO hRX hbX hTX hjo hne hlo hK hc hKc
  · have hRP : Reach bl P := by
      obtain ⟨π, hπ', -⟩ := hπ
      exact ssk_mid_reach hM (ssk_bpath_reach hπ' P List.mem_cons_self)
    obtain ⟨K, q, bq, s, v, J, bJ, kp, hTj, hKX, hcore, hJX, hGP⟩ :=
      midJoined_guardEdge_at hA hk0 hLP hO hRX hbX hTX hne hRP hbP hT hGX
    obtain ⟨e, hJP⟩ := hD P bP r d Y k0 L X bX s0 jo lo K q bq s v J bJ kp hπ hbP hT hs hk0 hmv hLP hO hRX hbX hTX
      hjo hne hlo hge hTj hKX hcore hJX
    exact hG P bP b' Y Y' r d hπ hbP hb hT hT' (hGP e hJP)

/-- **`MidTestSide` from `mid_src` and the open cases** (track O50n; meet mode `one = true`, COPY decisions on): the
jump `j` of `P` that the pass rewrites to `Y'` (`mid_jmp_side`) has `SideBad`; if another side of `P` chains to `Y'`
too, `MidTwinTest`; else the test side is the same after, and `SideBad`'s cases: a decided side goes over by
`mid_src` (`exU_test`, `exU_kid`, or the residual `MidJoinedTest`), a COPY kid guarded at a relay is
`MidRelayTest`, a COPY guard as an edge is `MidGuardTest`.  Given `mid_src`'s hypotheses at level `k`. -/
theorem midTestSide_of (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) (ha : Acyclic bl') {cp ge : Bool}
    (hcp : cp = true) {k : Nat}
    (hkey : ∀ j ≤ k, MidKey bl bl' (ExN bl true cp ge j) (ExU bl' true cp ge)
      (KidAt bl' (ExU bl' true cp ge) true false cp))
    (hKT : ∀ j < k, ∀ G, (∃ π, BPath bl' (G :: π) ∧ KeptPath (ExU bl' true cp ge) (G :: π)) →
      KidAt bl (ExN bl true cp ge j) true false cp G → KidAt bl' (ExU bl' true cp ge) true false cp G)
    (hB : ∀ j ≤ k, MidSrcByp bl bl' cp ge j) (hC : ∀ j ≤ k, MidCopyRes bl bl' cp ge j)
    (hNA : NoLti bl ∧ Compiler.ArityOK bl) (hRS : MidRelayStop fuel bl bl' cp ge)
    (hJ : MidJoinedTest bl bl' cp ge k) (hW : MidTwinTest bl bl' cp ge k) (hR : MidRelayTest bl bl' cp ge k)
    (hG : MidGuardTest bl bl' cp ge k) :
    MidTestSide bl bl' true cp ge k (ExU bl' true cp ge) (KidAt bl' (ExU bl' true cp ge) true false cp) := by
  intro P bP b' j' hπ hb hj hn hd hbP hKP hall
  have hRP' : Reach bl' P := by
    obtain ⟨π, hπ', -⟩ := hπ
    exact ssk_bpath_reach hπ' P List.mem_cons_self
  obtain ⟨bP0, f', hbP0, hf, rfl⟩ := hM.back hb
  rw [hbP] at hbP0
  cases hbP0
  have fin : ExU bl' true cp ge P j'.there ∨ KidAt bl' (ExU bl' true cp ge) true false cp j'.there → False :=
    fun h => h.elim hn hd
  obtain ⟨j, hj0, l, hl, -, ⟨jo, hjo, hne, lo, hlo⟩ | hside⟩ := mid_jmp_side hf hj
  · exact fin (hW P bP _ j jo l lo j'.there hπ hbP hb ⟨j', hj, rfl⟩ hj0 hjo hne hl hlo hKP (hall j l hj0 hl)
      (hall jo lo hjo hlo))
  rcases hall j l hj0 hl with ⟨r, d, hT, hs⟩ | ⟨hl0, hx, hK, ⟨c, w, hT⟩, hKc⟩ | ⟨hge, hGE⟩
  · have hT' := hside true r d hT
    rcases mid_src hM hA ha hcp hkey hKT hB (midSrcCopy_all hM ha hcp hkey hC) hNA hRS hs hπ with h | h | h
    · exact hn (exU_test hRP' hb hT' h)
    · exact hn (exU_kid h)
    · exact fin (hJ P bP _ r d j.there j'.there hπ hbP hb hT hT' hs h)
  · exact fin (hR P bP _ j l j'.there c w hπ hbP hb hj0 hl hl0 hx hK hKc hT (hside true c w hT) hKP)
  · obtain ⟨bP0, r, d, _, _, _, _, _, _, _, _, _, hb0, hT, _⟩ := id hGE
    rw [hbP] at hb0
    cases hb0
    exact fin (hG P bP _ j.there j'.there r d hπ hbP hb hT (hside true r d hT) hGE)

/-- A kept segment for more excluded edges is one for fewer (any inclusion; `keptPath_mono` asks it at reachable
edges of a path from `0`). -/
theorem keptPath_sub {ex ex' : Nat → Nat → Prop} (hex : ∀ P Y, ex P Y → ex' P Y) :
    ∀ l : List Nat, KeptPath ex' l → KeptPath ex l
  | Y :: P :: p, h => keptPath_cons.mpr ⟨fun hx => (keptPath_cons.mp h).1 (hex P Y hx),
      keptPath_sub hex (P :: p) (keptPath_cons.mp h).2⟩
  | [_], _ => trivial
  | [], _ => trivial

/-- **The key step at a level gives it at every level below** (the levels grow, `kc_exN_le`). -/
theorem midKey_le {one cp ge : Bool} {ex' : Nat → Nat → Prop} {dead : Nat → Prop} {j k : Nat} (hjk : j ≤ k)
    (h : MidKey bl bl' (ExN bl one cp ge k) ex' dead) : MidKey bl bl' (ExN bl one cp ge j) ex' dead := by
  intro P b' j' hπ hb hj hn hd
  obtain ⟨bP, i, l, h1, h2, h3, h4⟩ := h P b' j' hπ hb hj hn hd
  exact ⟨bP, i, l, h1, h2, h3, keptPath_sub (fun _ _ hx => kc_exN_le hjk hx) _ h4⟩

/-- **OPEN (track O50t; O50s 8.1, the remainder of `MidCorePass` by path splicing), kind STRUCTURAL FACT OF THE INPUT
(the levels): at a guard core in use whose kid `K`'s chain ends at `M`, when another side `jo` of `q` chains to `M`
too, that side's segment (the edge `q → jo.there` and `jo`'s chain `lo`) is kept at the level.**  `MidCorePass`
asks that no such side exists; this asks only that it be kept (`midCorePass_of` derives the rest), so it is a
narrowing.  Executed as `MidCorePass` (no such side at all: 0 of 9,485 cores on 8,456 maps, 0 at the 2,458
witness steps; 0 of 387 at relay kids), and in its stronger form over EVERY other side, chained to `M` or not
(`scratch-2026-12-09/track-o50t/R6.lean` mode `KG`, O50j's 2,458 witness steps, the `ge` levels `0`-`3`): at the 1,029
guard cores in use, the edge `q → jo.there` and every edge of `jo`'s relay chain are kept, 0 excluded. -/
def MidCoreSeg (bl bl' : Map Blob) (cp ge : Bool) (k : Nat) : Prop :=
  ∀ K q bq s v J bJ kp r w T, GuardCore bl (ExN bl true cp ge k) cp K q bq s v J bJ kp r w →
    CoreUsed bl bl' cp ge k K J T →
    ∀ lK M, SskChain bl K lK M → ∀ jo ∈ getJmps bq.fin, jo.there ≠ K → ∀ lo, SskChain bl jo.there lo M →
      KeptPath (ExN bl true cp ge k) (M :: (lo ++ [q]))

/-- **`MidCorePass` by path splicing** (track O50t; O50s 8.1): a kept path to `T` before (`mid_keptLift`, no kid at
`T` after) passes `K` (kept-dominated), hence `K`'s one kept predecessor `q` (`keptDom_of_only`), and `M`
(`sskChain_mem`: `T` is no relay, so not in `K`'s chain).  Its part after `M` replaced by `q`'s other side and
`jo`'s chain (kept, `MidCoreSeg`), then the kept path to `q`, is a kept path to `T`, so it passes `K`: not after `M`
nor at `M` unless the chain is empty (ranks), not in `jo`'s chain nor at `M = K` (a relay would enter `K` over a kept
edge, so it would be `q`, which ends in a test; `chain_seg_mem`), not `q` and not before `q` (ranks). -/
theorem midCorePass_of (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) {cp ge : Bool} {k : Nat}
    (hkey : MidKey bl bl' (ExN bl true cp ge k) (ExU bl' true cp ge) (KidAt bl' (ExU bl' true cp ge) true false cp))
    (hS : MidCoreSeg bl bl' cp ge k) : MidCorePass bl bl' cp ge k := by
  intro K q bq s v J bJ kp r w T hc hu lK M hlK jo hjo hne lo hlo
  have hseg := hS K q bq s v J bJ kp r w T hc hu lK M hlK jo hjo hne lo hlo
  obtain ⟨-, hRq, hbq, hO, hcut, -⟩ := hc
  obtain ⟨⟨π0, hπ0, hk0⟩, hKT, -, hdT, hTb⟩ := hu
  obtain ⟨ρ, hρ⟩ := hA
  -- `q` ends in a test: no relay
  have hqh : ∀ bz t, HoonMap.get bl q = some bz → bz.fin ≠ Termin.hop t := by
    intro bz t hz ht
    rw [hbq] at hz
    cases hz
    rw [ht] at hcut
    simp [TestSide] at hcut
  obtain ⟨⟨jK, hjK, hjKe⟩, -⟩ := kg_side_jmp hcut
  have hqK : ρ K < ρ q := hjKe ▸ hρ q bq jK hbq hjK
  have hK0 : K ≠ 0 := by
    intro e
    have := kc_rank_reach hρ hRq
    rw [e] at hqK
    omega
  -- a kept path to `T` before, through `K`, `q` and `M`
  obtain ⟨τ, hτ, hkτ, -⟩ := mid_keptLift hM (fun _ _ h => exU_kid h) hkey hπ0 T π0 rfl hk0 hdT
  have hKτ := hKT τ hτ hkτ
  obtain ⟨π1, hπ1, hk1⟩ := keptPath_at hτ hkτ K hKτ
  obtain ⟨σ, hσ, hkσ⟩ := keptPath_at hπ1 hk1 q (keptDom_of_only hO hK0 π1 hπ1 hk1)
  have hTl : T ∉ lK := fun h => hTb (ssk_chain_byp hlK T h)
  obtain ⟨pre, post, e⟩ := List.append_of_mem (sskChain_mem hlK hTl hτ hKτ)
  -- spliced: `q`'s other side and `jo`'s chain in place of the part after `M`
  have hν : BPath bl (M :: (lo ++ q :: σ)) := ssk_chain_bpath hlo (q :: σ) (BPath.step hσ hbq hjo)
  have hkν : KeptPath (ExN bl true cp ge k) (M :: (lo ++ q :: σ)) := keptPath_app lo M hseg hkσ
  have hsp : BPath bl (pre ++ M :: (lo ++ q :: σ)) := kc_splice hν hτ pre post e
  have hsk : KeptPath (ExN bl true cp ge k) (pre ++ M :: (lo ++ q :: σ)) :=
    keptPath_splice hkν pre (by rw [← e]; exact hkτ)
  have hq : ∃ rest, pre ++ M :: (lo ++ q :: σ) = T :: rest := by
    cases pre with
    | nil => simp only [List.nil_append, List.cons.injEq] at e; exact ⟨lo ++ q :: σ, by simp [e.1]⟩
    | cons c pre => simp only [List.cons_append, List.cons.injEq] at e; exact ⟨pre ++ M :: (lo ++ q :: σ), by simp [e.1]⟩
  obtain ⟨rest, hr⟩ := hq
  have hK := hKT rest (hr ▸ hsp) (hr ▸ hsk)
  rw [← hr] at hK
  have hMK : ρ M ≤ ρ K := (sskChain_rank hρ hlK).1
  have hRj : Reach bl jo.there := Reach.jump hRq hbq hjo
  rcases List.mem_append.mp hK with h | h
  · have := kc_path_rank2 hρ hsp pre rfl K h
    omega
  rcases List.mem_cons.mp h with hKM | h
  · -- `K = M`: `jo`'s chain enters `K` from a relay over a kept edge
    cases lo with
    | nil => exact hne ((sskChain_nil hlo rfl).trans hKM.symm)
    | cons y l0 =>
      obtain ⟨by', ty, hby, hfy, hty, hc0⟩ := sskChain_last hlo
      have hny := (keptPath_cons.mp hseg).1
      have e2 := hO y by' ty (ssk_chain_reach hc0 hRj) hby (by rw [hfy]; simp [getJmps]) (hty.trans hKM.symm)
        (hKM ▸ hny)
      subst e2
      exact hqh by' ty hby hfy
  rcases List.mem_append.mp h with h | h
  · rcases chain_seg_mem hRj hlo hseg h with e' | ⟨z, bz, t, hRz, hbz, hft, htz, hnz⟩
    · exact hne e'.symm
    · have e2 := hO z bz t hRz hbz (by rw [hft]; simp [getJmps]) htz hnz
      subst e2
      exact hqh bz t hbz hft
  rcases List.mem_cons.mp h with h | h
  · rw [h] at hqK
    exact Nat.lt_irrefl _ hqK
  · have := kc_path_rank hρ hσ rfl K h
    omega

/-- **The key step over the unions from the named premises** (track O50s; the level induction that ties O50h's
`midKey_ExU_open` to `mid_src`): at each level `k`, given the key step there, the key step at every level below
(`midKey_le`) and the kid transport below (`mid_kid_of_open` from `hopen` there) feed `midTestSide_of`, whose open
cases are discharged by `midJoinedTest_of` (from `MidGuardTest`, `MidGuardDom`, `MidJoinedRest`), `midGuardTest_of`
(from `midCoreAfter_of`: `MidCorePass`, `MidCoreRes`; the relay kid by `MidRelayStop`, `midGuardRelay_of`) and the
named premises.  Hypotheses left (the map of `Compiler.MidKeeps`' key step, report `track-O50s.md`): the kid transport
at a DIRECT or COPY kid or a bypassable ORPHAN (`hopen`), `NoLti`, the arity, test sides without arguments (`TwoNA`),
and the OPEN `RelayLive` (track O50t: gives `MidRelayStop`, `midRelayStop_of`), `MidSrcByp`, `MidCopyRes`,
`MidJoinedRest`, `MidGuardDom`, `MidTwinTest`, `MidRelayTest`, `MidCoreSeg` (track O50t: gives `MidCorePass`,
`midCorePass_of`), `MidCoreRes`.  Track M17 narrowed three of them to their use (track M14 executed them as stated:
each failed where the proof does not use it, with `MidKey` over the unions true at every failing step): `hopen`'s
third disjunct asks an ORPHAN (as stated it was false at every kept relay: 7,191 of 7,191 checks on O50j's loop
steps); `MidCoreRes` asks a relay knower only to survive the pass (dominate the kept `~` sources after);
`MidCopyRes` takes `MidSrcCopy`'s COPY-decision hypotheses.  The narrowed `hopen` executed (`scratch-2026-12-09b/
track-m17/M17.lean`): vacuous on O50j's 1,817 loop middle steps (3,422 of 3,422 instances: no DIRECT or COPY kid and
no bypassable ORPHAN kept-dominates a block on a kept path after), 14 checks (all COPY) and 0 failures on the
registered corpus's 73 middle steps. -/
theorem midKey_ExU_of (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) (ha : Acyclic bl') {cp ge : Bool}
    (hcp : cp = true) (hge : ge = true)
    (hopen : ∀ k, MidKey bl bl' (ExN bl true cp ge k) (ExU bl' true cp ge) (KidAt bl' (ExU bl' true cp ge) true false cp) →
      ∀ G K, (∃ π, BPath bl' (G :: π) ∧ KeptPath (ExU bl' true cp ge) (G :: π)) → KeptDom bl (ExN bl true cp ge k) K G →
        (KidDirect bl (ExN bl true cp ge k) true false cp K ∨ KidCopy bl (ExN bl true cp ge k) true false cp K G ∨
          (KidOrphan bl (ExN bl true cp ge k) K ∧ SskByp bl K)) → KidAt bl' (ExU bl' true cp ge) true false cp G)
    (hNA : NoLti bl ∧ Compiler.ArityOK bl)
    (hTw : ∀ X bX j, HoonMap.get bl X = some bX → j ∈ getJmps bX.fin → ∀ s v L, TestSide true s v L bX.fin →
      j.args = [])
    (hRL : RelayLive bl cp ge)
    (hB : ∀ k, MidSrcByp bl bl' cp ge k) (hC : ∀ k, MidCopyRes bl bl' cp ge k)
    (hJR : ∀ k, MidJoinedRest bl bl' cp ge k) (hGD : ∀ k, MidGuardDom bl bl' cp ge k)
    (hW : ∀ k, MidTwinTest bl bl' cp ge k) (hR : ∀ k, MidRelayTest bl bl' cp ge k)
    (hCP : ∀ k, MidCoreSeg bl bl' cp ge k) (hCR : ∀ k, MidCoreRes bl bl' cp ge k) :
    MidKey bl bl' (ExU bl true cp ge) (ExU bl' true cp ge) (KidAt bl' (ExU bl' true cp ge) true false cp) := by
  have hRS : MidRelayStop fuel bl bl' cp ge := midRelayStop_of hA hTw hRL
  refine midKey_ExU_open hM hcp ha hopen fun k hk => ?_
  have hkey : ∀ j ≤ k, MidKey bl bl' (ExN bl true cp ge j) (ExU bl' true cp ge)
      (KidAt bl' (ExU bl' true cp ge) true false cp) := fun j hj => midKey_le hj hk
  have hKT : ∀ j < k, ∀ G, (∃ π, BPath bl' (G :: π) ∧ KeptPath (ExU bl' true cp ge) (G :: π)) →
      KidAt bl (ExN bl true cp ge j) true false cp G → KidAt bl' (ExU bl' true cp ge) true false cp G :=
    fun j hj G hG h => mid_kid_of_open hM ha (hkey j (Nat.le_of_lt hj)) (hopen j (hkey j (Nat.le_of_lt hj))) hG h
  have hCA : MidCoreAfter bl bl' cp ge k :=
    midCoreAfter_of hM hA ha hcp hkey hKT (fun j _ => hB j) (fun j _ => hC j) hNA hRS
      (midCorePass_of hM hA hk (hCP k)) (hCR k)
  have hG : MidGuardTest bl bl' cp ge k := midGuardTest_of hM hA ha hge hk hCA hRS hNA
  exact midTestSide_of hM hA ha hcp hkey hKT (fun j _ => hB j) (fun j _ => hC j) hNA hRS
    (midJoinedTest_of hM hA hG (hGD k) (hJR k)) (hW k) (hR k) hG

end mid

#check @mid_jmp_side
#check @testSide_not_byp
#check @not_sskByp_tested
#check @midSrcCopy_all
#check @MidJoinedTest
#check @MidJoinedRest
#check @MidGuardDom
#check @midJoined_guardEdge_at
#check @midJoinedTest_of
#check @MidTwinTest
#check @MidRelayTest
#check @MidGuardTest
#check @rj_stop
#check @rh_stop
#check @GuardCore
#check @CoreUsed
#check @MidCoreAfter
#check @MidCorePass
#check @MidGuardRelay
#check @MidCoreSeg
#check @midCorePass_of
#check @RelayInto
#check @MidCoreRes
#check @mid_edgeIn_kept
#check @mid_core_val
#check @mid_core_sig
#check @midCoreAfter_of
#check @MidCopyRes
#check @midSrcCopy_of
#check @mid_test_at
#check @midGuardRelay_of
#check @midGuardTest_of
#check @midTestSide_of
#check @keptPath_sub
#check @midKey_le
#check @midKey_ExU_of

end Opt
end SkaModel
end Formalization
