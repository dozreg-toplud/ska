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

/-- **A jump after and the jump before it rewrites** (track O50n): every jump `j'` of the new end is the rewrite of a
jump `j` of the old end (its chain of bypassed blocks ends at `j'.there`), and either another jump of the old end,
with another target, chains to `j'.there` too (the test is JOINED there), or every test side of `j.there` before is
the same test side of `j'.there` after. -/
theorem mid_jmp_side {f f' : Termin} (h : middleFin bl (readersOf bl) fuel f = some f') {j' : Jmp}
    (hj' : j' ∈ getJmps f') :
    ∃ j ∈ getJmps f, ∃ l, SskChain bl j.there l j'.there ∧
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
    exact ⟨t, by simp [getJmps], l, hl, hnt (fun _ _ _ _ h => by simp [TestSide] at h) t l hl⟩
  | clq s z o | eqq _ s z o =>
    simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    obtain ⟨⟨lz, hlz⟩, -⟩ := ssk_rj fuel z z' hz
    obtain ⟨⟨lo, hlo⟩, -⟩ := ssk_rj fuel o o' ho
    simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl | rfl
    · exact ⟨z, by simp [getJmps], lz, hlz, hnt (fun _ _ _ _ h => by simp [TestSide] at h) z lz hlz⟩
    · exact ⟨o, by simp [getJmps], lo, hlo, hnt (fun _ _ _ _ h => by simp [TestSide] at h) o lo hlo⟩
  | brn s z o =>
    simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    obtain ⟨⟨lz, hlz⟩, -⟩ := ssk_rj fuel z z' hz
    obtain ⟨⟨lo, hlo⟩, -⟩ := ssk_rj fuel o o' ho
    simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl | rfl
    · refine ⟨z, by simp [getJmps], lz, hlz, ?_⟩
      by_cases e : o'.there = j'.there ∧ o.there ≠ z.there
      · exact Or.inl ⟨o, by simp [getJmps], e.2, lo, e.1 ▸ hlo⟩
      · refine Or.inr fun all r d hT => ?_
        obtain ⟨rfl, hT⟩ := hT
        refine ⟨rfl, ?_⟩
        rcases hT with ⟨rfl, -, hne⟩ | ⟨-, -, hne⟩
        · exact Or.inl ⟨rfl, rfl, fun h => e ⟨h, hne⟩⟩
        · exact absurd rfl hne
    · refine ⟨o, by simp [getJmps], lo, hlo, ?_⟩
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
    · refine ⟨z, by simp [getJmps], lz, hlz, ?_⟩
      by_cases e : o'.there = j'.there ∧ o.there ≠ z.there
      · exact Or.inl ⟨o, by simp [getJmps], e.2, lo, e.1 ▸ hlo⟩
      · refine Or.inr fun all r d hT => ?_
        obtain ⟨rfl, hT⟩ := hT
        refine ⟨rfl, ?_⟩
        rcases hT with ⟨rfl, -, hne⟩ | ⟨-, -, -, hne⟩
        · exact Or.inl ⟨rfl, rfl, fun h => e ⟨h, hne⟩⟩
        · exact absurd rfl hne
    · refine ⟨o, by simp [getJmps], lo, hlo, ?_⟩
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
    exact ⟨j', hj', [], SskChain.refl _, hnt (fun _ _ _ _ h => by simp [TestSide] at h) j' [] (SskChain.refl _)⟩

/-- **OPEN (track O50n), kind SIMULATION LEMMA: the JOINED residual at the decided block itself.**  `P` knows
`r = 1 - d` before at level `k`, its end after tests `r` with `Y'` on the side `d`, and `mid_src` lost the fact under
the residual `MidJoined` at `P`: the edge is excluded after, or `Y'` has a kid after.  Its guard case with the
residual's register `s0 = r` is `midJoined_guard_cons` at `T = P` (EXECUTED as O50m's `jgStep` consumers, FULL
domination: 190 of 190 guard edges after); the residual's register is not recorded by `MidJoined` (O50m's FACT mode:
every lost fact is on `s0`, 110 of 110), and `Dom J P` is not implied by `L` kept-dominating `P`. -/
def MidJoinedTest (bl bl' : Map Blob) (cp ge : Bool) (k : Nat) : Prop :=
  ∀ P b' r d Y', (∃ π, BPath bl' (P :: π) ∧ KeptPath (ExU bl' true cp ge) (P :: π)) → HoonMap.get bl' P = some b' →
    TestSide true r d Y' b'.fin → Src bl (ExN bl true cp ge k) true false cp P r (1 - d) →
    MidJoined bl true cp ge k P →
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

/-- **OPEN (track O50n; O50m 3.1), kind SIMULATION LEMMA: the COPY core of a guard goes over.**  For the core of a
`GuardEdge` before at level `k` (the kid `K`, its one kept predecessor `q` whose test has `K` on its side
`s = 1 - v`, the join `J ≠ 0` dominating `q` with `s` its parameter `kp`, the value edges into `J` known `= v`, the
`~` edges' knower of `r = w`), whose kid kept-dominates a block `T` a kept path reaches after, dominated by `J`,
without a kid after: the pass conditions (`K` and `J` not bypassable, no other side of `q` chained to `K`) and the
core's knowledge after (the value edges into `J` after, the `~` knower after).  The knowledge is aim 2 of O50n. -/
def MidCoreAfter (bl bl' : Map Blob) (cp ge : Bool) (k : Nat) : Prop :=
  ∀ K q bq s v J bJ kp r w T, J ≠ 0 → Reach bl q → HoonMap.get bl q = some bq →
    OnlyPred bl (ExN bl true cp ge k) K q → TestSide true s (1 - v) K bq.fin → Dom bl J q →
    HoonMap.get bl J = some bJ → bJ.par[kp]? = some s →
    (∀ E u, EdgeIn bl J kp E (some u) → ¬ ExN bl true cp ge k E J → Src bl (ExN bl true cp ge k) true false cp E u v) →
    Knows bl (ExN bl true cp ge k) true false cp (fun E => EdgeIn bl J kp E none ∧ ¬ ExN bl true cp ge k E J) r w →
    (∃ π, BPath bl' (T :: π) ∧ KeptPath (ExU bl' true cp ge) (T :: π)) → KeptDom bl (ExN bl true cp ge k) K T →
    Dom bl J T → ¬ KidAt bl' (ExU bl' true cp ge) true false cp T →
    ¬ SskByp bl K ∧ ¬ SskByp bl J ∧ (∀ jo ∈ getJmps bq.fin, jo.there ≠ K → ∀ lo, ¬ SskChain bl jo.there lo K) ∧
    (∀ E u, EdgeIn bl' J kp E (some u) → ¬ ExU bl' true cp ge E J →
      Src bl' (ExU bl' true cp ge) true false cp E u v) ∧
    Knows bl' (ExU bl' true cp ge) true false cp (fun E => EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J) r w

/-- Two sides of one test with the same register and the same target have the same value. -/
theorem testSide_val {all all' : Bool} {s s' a b L : Nat} {f : Termin} (h1 : TestSide all s a L f)
    (h2 : TestSide all' s' b L f) : a = b := by
  cases f with
  | brn _ z o =>
    obtain ⟨-, h1⟩ := h1
    obtain ⟨-, h2⟩ := h2
    rcases h1 with ⟨rfl, h1, h1'⟩ | ⟨rfl, h1, h1'⟩ <;> rcases h2 with ⟨rfl, h2, h2'⟩ | ⟨rfl, h2, h2'⟩
    all_goals first | rfl | exact absurd h2 h1'
  | brz _ z o =>
    obtain ⟨-, h1⟩ := h1
    obtain ⟨-, h2⟩ := h2
    rcases h1 with ⟨rfl, h1, h1'⟩ | ⟨-, rfl, h1, h1'⟩ <;> rcases h2 with ⟨rfl, h2, h2'⟩ | ⟨-, rfl, h2, h2'⟩
    all_goals first | rfl | exact absurd h2 h1'
  | _ => simp [TestSide] at h1

/-- **`MidGuardTest` from the COPY core's passage** (track O50n): `mid_guardEdge` at `T = P`, whose `Dom J P` and
kept domination by `K` are the guard's own clauses; the guarded register and side are the test's after
(`kr_side_reg`, `testSide_val`). -/
theorem midGuardTest_of (hM : MidBlocks fuel bl bl') (hA : Acyclic bl) (ha : Acyclic bl') {cp ge : Bool}
    (hge : ge = true) {k : Nat}
    (hkey : MidKey bl bl' (ExN bl true cp ge k) (ExU bl' true cp ge) (KidAt bl' (ExU bl' true cp ge) true false cp))
    (hC : MidCoreAfter bl bl' cp ge k) : MidGuardTest bl bl' cp ge k := by
  intro P bP b' Y Y' r d hP hbP hb hT hT' hG
  by_cases hdP : KidAt bl' (ExU bl' true cp ge) true false cp P
  · exact Or.inl (exU_kid hdP)
  obtain ⟨bP0, r0, d0, K, q, bq, s, v, J, bJ, kp, -, hbP0, hT0, hKP, hJ0, hRq, hbq, hO, hcut, hdJ, hJP, hbJ, hkp,
    hval, hsig⟩ := hG
  rw [hbP] at hbP0
  cases hbP0
  have e1 : r0 = r := kr_side_reg hT0 hT
  have e2 : d0 = d := testSide_val hT0 hT
  subst e1 e2
  obtain ⟨hKb, hJb, hnj, hval', hsig'⟩ :=
    hC K q bq s v J bJ kp _ _ P hJ0 hRq hbq hO hcut hdJ hbJ hkp hval hsig hP hKP hJP hdP
  exact Or.inl (mid_guardEdge hM hA ha hge hkey hJ0 hRq hbq hO hcut hdJ hbJ hkp hKb hJb hnj hP hb hT' hKP hJP
    hval' hsig')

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
    (hB : ∀ j ≤ k, MidSrcByp bl bl' cp ge j) (hC : ∀ j ≤ k, MidSrcCopy bl bl' cp ge j)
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
  obtain ⟨j, hj0, l, hl, ⟨jo, hjo, hne, lo, hlo⟩ | hside⟩ := mid_jmp_side hf hj
  · exact fin (hW P bP _ j jo l lo j'.there hπ hbP hb ⟨j', hj, rfl⟩ hj0 hjo hne hl hlo hKP (hall j l hj0 hl)
      (hall jo lo hjo hlo))
  rcases hall j l hj0 hl with ⟨r, d, hT, hs⟩ | ⟨hl0, hx, hK, ⟨c, w, hT⟩, hKc⟩ | ⟨hge, hGE⟩
  · have hT' := hside true r d hT
    rcases mid_src hM hA ha hcp hkey hKT hB hC hs hπ with h | h | h
    · exact hn (exU_test hRP' hb hT' h)
    · exact hn (exU_kid h)
    · exact fin (hJ P _ r d j'.there hπ hb hT' hs h)
  · exact fin (hR P bP _ j l j'.there c w hπ hbP hb hj0 hl hl0 hx hK hKc hT (hside true c w hT) hKP)
  · obtain ⟨bP0, r, d, _, _, _, _, _, _, _, _, _, hb0, hT, _⟩ := id hGE
    rw [hbP] at hb0
    cases hb0
    exact fin (hG P bP _ j.there j'.there r d hπ hbP hb hT (hside true r d hT) hGE)

end mid

#check @mid_jmp_side
#check @MidJoinedTest
#check @MidTwinTest
#check @MidRelayTest
#check @MidGuardTest
#check @MidCoreAfter
#check @testSide_val
#check @midGuardTest_of
#check @midTestSide_of

end Opt
end SkaModel
end Formalization
