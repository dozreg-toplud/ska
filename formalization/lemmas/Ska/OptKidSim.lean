import lemmas.Ska.OptKidGate

/-!
# `KidGate` through a pass that merges blocks (track O36)

O33's pass form is `KidGate true` (`KidPass`, `lemmas/Ska/OptKidGate.lean`), executed after every pass
of every round on all 1,076 raw straights.  Here the transport of `KidGate one` (either mode) through a
pass described by a map `hd` from each reachable block before to the block that holds it after
(**`KSim`**): reachability goes over (`reach`), and a path after lifts to a path before whose edges are
kept where the path after keeps them, but merged hops (`lift`, track O40; so domination goes over,
`KSim.dom`, and so does domination over the kept edges unless the block after has a kid, `KSim.keptDom`);
every reachable edge `P → Y` before
either CROSSES (`Y` stays itself, and `hd P` keeps the jumps and test sides of `P`, `FinSim`) or is INTERNAL (`P` ends in a hop to `Y`,
`Y` is merged into `hd P`, and `hd P` holds a `%mov u s` for every argument `u` the hop passes to a
parameter `s` of `Y`); every reachable edge after is the edge of a block before (`back`); copies and
parameters of kept joins stay (`mov`, `par`); no edge enters `0`.  This is `+remove-hops`
(`OptHopsBlocks.lean`: `hd` the head of the chain, `MTail`).

**`KSim.kidGate`**: under `KSim`, and if every bad block after holds a bad block before, `KidGate one`
before gives `KidGate one` after, level by level (`KSim.levels`: the edges excluded at level `k`
before are excluded at level `k` after, and a kid of level `k` before gives one of level `k` after).
The cases, all of O33's evidence for `+remove-hops`:
* DIRECT stays DIRECT (a test edge crosses);
* COPY at a join that stays stays COPY; at a join merged into its one hop predecessor `P` it becomes
  DIRECT through the copy `%mov u s` (`witHop`, `Src.mov`) when `P` passes a register, the guard's
  test kid DIRECT when `P` passes `~` (the knower above `P` now dominates the guard's test), and an
  ORPHAN when the edge from `P` is excluded (then `P` is dead, so is the kid's own predecessor);
* `Src.meet` at a join merged into `E0` becomes `E0`'s fact (`src_dom`).
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ## Small facts -/

/-- A reachable block that is not the entry has a reachable predecessor. -/
theorem kg_reach_pred {bl : Map Blob} {J : Nat} (h : Reach bl J) (h0 : J ≠ 0) :
    ∃ P bP j, Reach bl P ∧ HoonMap.get bl P = some bP ∧ j ∈ getJmps bP.fin ∧ j.there = J := by
  cases h with
  | zero => exact absurd rfl h0
  | jump hR hb hj => exact ⟨_, _, _, hR, hb, hj, rfl⟩

/-- A block that dominates a reachable block is reachable. -/
theorem kg_dom_reach {bl : Map Blob} {D E : Nat} (hd : Dom bl D E) (hE : Reach bl E) : Reach bl D := by
  obtain ⟨π, hπ⟩ := awi_reach_bpath hE
  exact ssk_bpath_reach hπ D (hd π hπ)

/-- **A kid of `G` is a kid of every block `G` dominates.** -/
theorem kidAt_dom {bl : Map Blob} {ex : Nat → Nat → Prop} {one pz : Bool} {G G' : Nat} (h : KidAt bl ex one pz cp G)
    (hd : KeptDom bl ex G G') : KidAt bl ex one pz cp G' := by
  obtain ⟨K, hK, hk | hk | hk⟩ := h
  · exact ⟨K, keptDom_trans hK hd, Or.inl hk⟩
  · obtain ⟨q, bq, s, v, J, bJ, k, hJ0, hR, hb, hO, hT, hdJ, hbJ, hkk, hval, hsig⟩ := hk
    refine ⟨K, keptDom_trans hK hd, Or.inr (Or.inl ⟨q, bq, s, v, J, bJ, k, hJ0, hR, hb, hO, hT, hdJ, hbJ, hkk,
      hval, ?_⟩)⟩
    rcases hsig with h0 | ⟨L, X, bX, c, w, hL, hrest⟩
    · exact Or.inl h0
    · exact Or.inr ⟨L, X, bX, c, w, keptDom_trans hL hd, hrest⟩
  · exact ⟨K, keptDom_trans hK hd, Or.inr (Or.inr hk)⟩

/-- **The levels grow**: an edge excluded at level `k` is excluded at level `k + 1`. -/
theorem exN_succ {bl : Map Blob} {one : Bool} : ∀ k P Y, ExN bl one cp ge k P Y → ExN bl one cp ge (k + 1) P Y
  | 0, _, _, h => h.elim
  | k + 1, P, Y, h => by
    rcases h with h | ⟨bP, r, d, hR, hb, hT, hs⟩ | ⟨hge, hG⟩
    · exact Or.inl (kidAt_mono (fun P Y _ => exN_succ k P Y) (fun h => h) (fun h => absurd h Bool.false_ne_true) id h)
    · exact Or.inr (Or.inl ⟨bP, r, d, hR, hb, hT, src_mono (fun P Y _ => exN_succ k P Y) (fun h => h) (fun h => absurd h Bool.false_ne_true) id hs⟩)
    · exact Or.inr (Or.inr ⟨hge, guardEdge_mono (fun P Y _ => exN_succ k P Y) id id hG⟩)

/-- An excluded edge out of a block that ends in a hop leaves a block of the level below (a hop is no
test). -/
theorem kg_dead_hop {bl : Map Blob} {one : Bool} {k P Y : Nat} {bP : Blob} {j : Jmp}
    (hx : ExN bl one cp ge (k + 1) P Y) (hb : HoonMap.get bl P = some bP) (hf : bP.fin = Termin.hop j) :
    KidAt bl (ExN bl one cp ge k) one false cp P := by
  rcases hx with h | ⟨bP', r, d, -, hb', hT, -⟩ | ⟨-, bP', r, d, -, -, -, -, -, -, -, -, -, hb', hT, -⟩
  · exact h
  · rw [hb] at hb'; cases hb'
    rw [hf] at hT; simp [TestSide] at hT
  · rw [hb] at hb'; cases hb'
    rw [hf] at hT; simp [TestSide] at hT

/-! ## The simulation -/

/-- **The terminator after keeps the jumps and the test sides of the one before** (track O50b: a crossing
edge's block keeps its terminator under `+remove-hops`, `FinSim.of_eq`; `+remove-useless-branching` turns a test
whose two sides are the same argument-free jump into a hop there, which has no test side either). -/
def FinSim (f' f : Termin) : Prop :=
  (∀ j ∈ getJmps f, j ∈ getJmps f') ∧ ∀ all s v L, TestSide all s v L f → TestSide all s v L f'

theorem FinSim.of_eq {f' f : Termin} (e : f' = f) : FinSim f' f :=
  e ▸ ⟨fun _ h => h, fun _ _ _ _ h => h⟩

/-- **A pass as a map `hd` of the reachable blocks** (see the header). -/
structure KSim (bl bl' : Map Blob) (hd : Nat → Nat) : Prop where
  reach : ∀ x, Reach bl x → Reach bl' (hd x)
  lift : ∀ (ex' : Nat → Nat → Prop) o π', BPath bl' (o :: π') → KeptPath ex' (o :: π') → ∀ x, Reach bl x →
    hd x = o → ∃ π, BPath bl (x :: π) ∧ (∀ y ∈ x :: π, hd y ∈ o :: π') ∧
      KeptPath (fun P Y => ex' (hd P) Y ∧ ¬ (hd Y = hd P ∧ ∃ bP j, HoonMap.get bl P = some bP ∧
        bP.fin = Termin.hop j ∧ j.there = Y)) (x :: π)
  edge : ∀ P bP j, Reach bl P → HoonMap.get bl P = some bP → j ∈ getJmps bP.fin →
    (hd j.there = j.there ∧ ∃ b', HoonMap.get bl' (hd P) = some b' ∧ FinSim b'.fin bP.fin) ∨
    (hd j.there = hd P ∧ bP.fin = Termin.hop j ∧ ∃ bY b', HoonMap.get bl j.there = some bY ∧
      HoonMap.get bl' (hd P) = some b' ∧
      ∀ (k u s : Nat), (j.args[k]?).join = some u → bY.par[k]? = some s → Pole.mov u s ∈ b'.body)
  back : ∀ p' b' j', Reach bl' p' → HoonMap.get bl' p' = some b' → j' ∈ getJmps b'.fin →
    ∃ P bP, Reach bl P ∧ hd P = p' ∧ HoonMap.get bl P = some bP ∧ j' ∈ getJmps bP.fin
  mov : ∀ D bD u s, Reach bl D → HoonMap.get bl D = some bD → Pole.mov u s ∈ bD.body →
    ∃ b', HoonMap.get bl' (hd D) = some b' ∧ Pole.mov u s ∈ b'.body
  par : ∀ J bJ, Reach bl J → hd J = J → HoonMap.get bl J = some bJ →
    ∃ bJ', HoonMap.get bl' J = some bJ' ∧ bJ'.par = bJ.par
  zero : ∀ P bP j, Reach bl P → HoonMap.get bl P = some bP → j ∈ getJmps bP.fin → j.there ≠ 0
  noBack : ∀ P bP j, Reach bl P → HoonMap.get bl P = some bP → j ∈ getJmps bP.fin → hd P ≠ j.there

section
variable {bl bl' : Map Blob} {hd : Nat → Nat}

theorem keptPath_false : ∀ l : List Nat, KeptPath (fun _ _ => False) l
  | [] => trivial
  | [_] => trivial
  | _ :: _ :: l => keptPath_cons.mpr ⟨id, keptPath_false (_ :: l)⟩

/-- **Domination goes over** (`lift` with nothing excluded). -/
theorem KSim.dom (S : KSim bl bl' hd) : ∀ A B, Reach bl B → Dom bl A B → Dom bl' (hd A) (hd B) := by
  intro A B hRB h π' hπ'
  obtain ⟨π, hπ, hmem, -⟩ := S.lift (fun _ _ => False) _ π' hπ' (keptPath_false _) B hRB rfl
  exact hmem A (h π hπ)

/-- **A kept path after lifts to a kept path before** (track O40; O50: cut out of `keptDom`), unless the
block after has a kid already: an edge of the lifted path that the level before excludes is a merged
hop (`hdK`: then the block after has a kid, or `hdE`: its edges out are excluded after). -/
theorem KSim.keptLift (S : KSim bl bl' hd) {ex ex' : Nat → Nat → Prop} {one : Bool}
    (hex : ∀ P Y, Reach bl P → ex P Y → ex' (hd P) Y)
    (hdK : ∀ P bP j, Reach bl P → HoonMap.get bl P = some bP → bP.fin = Termin.hop j → hd j.there = hd P →
      ex P j.there → ∀ G', Dom bl' (hd P) G' → KidAt bl' ex' one false cp G')
    (hdE : ∀ P bP j, Reach bl P → HoonMap.get bl P = some bP → bP.fin = Termin.hop j → hd j.there = hd P →
      ex P j.there → ∀ G' Y', Dom bl' (hd P) G' → ex' G' Y')
    {B : Nat} (hRB : Reach bl B) (hK : ¬ KidAt bl' ex' one false cp (hd B)) {π' : List Nat}
    (hπ' : BPath bl' (hd B :: π')) (hk' : KeptPath ex' (hd B :: π')) :
    ∃ π, BPath bl (B :: π) ∧ (∀ y ∈ B :: π, hd y ∈ hd B :: π') ∧ KeptPath ex (B :: π) := by
  obtain ⟨π, hπ, hmem, hk1⟩ := S.lift ex' _ π' hπ' hk' B hRB rfl
  refine ⟨π, hπ, hmem, keptPath_of_edges hπ hk1 fun P bP j hP hRP hbP hj hn hx => ?_⟩
  have hx' := hex P j.there hRP hx
  have hin : hd j.there = hd P ∧ ∃ bP j', HoonMap.get bl P = some bP ∧ bP.fin = Termin.hop j' ∧
      j'.there = j.there := Classical.byContradiction fun hn' => hn ⟨hx', hn'⟩
  obtain ⟨hhd, bP', j', hbP', hf, he⟩ := hin
  have hxj : ex P j'.there := he ▸ hx
  have hhd' : hd j'.there = hd P := he ▸ hhd
  rcases List.mem_cons.mp (hmem P hP) with e | hPm
  · exact hK (e ▸ hdK P bP' j' hRP hbP' hf hhd' hxj (hd P) (fun _ _ => List.mem_cons_self))
  · obtain ⟨Z, hZ⟩ := keptPath_out hk' hPm
    exact hZ (hdE P bP' j' hRP hbP' hf hhd' hxj (hd P) Z (fun _ _ => List.mem_cons_self))

/-- **Kept domination goes over** (track O40), unless the block after has a kid already (`keptLift`). -/
theorem KSim.keptDom (S : KSim bl bl' hd) {ex ex' : Nat → Nat → Prop} {one : Bool}
    (hex : ∀ P Y, Reach bl P → ex P Y → ex' (hd P) Y)
    (hdK : ∀ P bP j, Reach bl P → HoonMap.get bl P = some bP → bP.fin = Termin.hop j → hd j.there = hd P →
      ex P j.there → ∀ G', Dom bl' (hd P) G' → KidAt bl' ex' one false cp G')
    (hdE : ∀ P bP j, Reach bl P → HoonMap.get bl P = some bP → bP.fin = Termin.hop j → hd j.there = hd P →
      ex P j.there → ∀ G' Y', Dom bl' (hd P) G' → ex' G' Y')
    {A B : Nat} (hRB : Reach bl B) (h : KeptDom bl ex A B) :
    KeptDom bl' ex' (hd A) (hd B) ∨ KidAt bl' ex' one false cp (hd B) := by
  by_cases hK : KidAt bl' ex' one false cp (hd B)
  · exact Or.inr hK
  refine Or.inl fun π' hπ' hk' => ?_
  obtain ⟨π, hπ, hmem, hk1⟩ := S.keptLift hex hdK hdE hRB hK hπ' hk'
  exact hmem A (h π hπ hk1)

/-- A test edge crosses. -/
theorem KSim.test (S : KSim bl bl' hd) {P : Nat} {bP : Blob} {all : Bool} {s v Y : Nat}
    (hR : Reach bl P) (hb : HoonMap.get bl P = some bP) (hT : TestSide all s v Y bP.fin) :
    hd Y = Y ∧ ∃ b', HoonMap.get bl' (hd P) = some b' ∧ TestSide all s v Y b'.fin := by
  obtain ⟨⟨j, hj, he⟩, -⟩ := kg_side_jmp hT
  rcases S.edge P bP j hR hb hj with ⟨h1, b', hb', hf⟩ | ⟨-, hf, -⟩
  · exact ⟨he ▸ h1, b', hb', hf.2 _ _ _ _ hT⟩
  · rw [hf] at hT; simp [TestSide] at hT

theorem KSim.onlyPred (S : KSim bl bl' hd) {ex ex' : Nat → Nat → Prop}
    (hex : ∀ P Y, Reach bl P → ex P Y → ex' (hd P) Y) {K q : Nat} (h : OnlyPred bl ex K q) :
    OnlyPred bl' ex' K (hd q) := by
  intro p' b' j' hR hb hj he hn
  obtain ⟨P, bP, hRP, rfl, hbP, hjP⟩ := S.back p' b' j' hR hb hj
  rw [h P bP j' hRP hbP hjP he fun hx => hn (hex P K hRP hx)]

/-- **`Src` goes over** (the meet at a merged join is its one predecessor's fact).  With the parameter
rule (`pz`, track O50): at a join that stays, a kept value edge before leaves one kept after (`hpar`); at a
join merged into its one hop predecessor `E0` the parameter is the copy `%mov u0 s` there (`Src.mov`).  The
COPY decision (`cp`, track O50e) goes over the same way, through its value edge `E0` (kept or not): its `~`
edges after are edges before, so excluded. -/
theorem KSim.src (S : KSim bl bl' hd) {ex ex' : Nat → Nat → Prop} {one pz : Bool}
    (hex : ∀ P Y, Reach bl P → ex P Y → ex' (hd P) Y)
    (hpar : pz = true → ∀ J k E u, EdgeIn bl J k E (some u) → ¬ ex E J → hd J = J →
      ∃ E' u', EdgeIn bl' J k E' (some u') ∧ ¬ ex' E' J)
    {q s v : Nat} (h : Src bl ex one pz cp q s v) :
    Reach bl q → Src bl' ex' one pz cp (hd q) s v := by
  induction h with
  | @behind q s v hB =>
    intro hRq
    obtain ⟨L, X, bX, hdom, hO, hRX, hbX, hT⟩ := hB
    obtain ⟨hL, b', hb', hf⟩ := S.test hRX hbX hT
    have hd' := S.dom L q hRq hdom
    rw [hL] at hd'
    exact Src.behind ⟨L, hd X, b', hd', S.onlyPred hex hO, S.reach X hRX, hb', hf⟩
  | @mov q s v D u bD hRD hDq hbD hm _ ih =>
    intro hRq
    obtain ⟨b', hb', hm'⟩ := S.mov D bD u s hRD hbD hm
    exact Src.mov (S.reach D hRD) (S.dom D q hRq hDq) hb' hm' (ih hRD)
  | @meet q s v J E0 bE0 j0 hJ0 hJq hRE0 hbE0 hj0 he0 _ _ h1 ih0 ih =>
    intro hRq
    have hd' := S.dom J q hRq hJq
    rcases S.edge E0 bE0 j0 hRE0 hbE0 hj0 with ⟨hJ, b', hb', hf⟩ | ⟨hJ, -, -⟩
    · rw [he0] at hJ
      rw [hJ] at hd'
      refine Src.meet hJ0 hd' (S.reach E0 hRE0) hb' (hf.1 j0 hj0) he0 (ih0 hRE0) ?_ ?_
      · intro p' b2 j' hR hb hj he hn
        obtain ⟨P, bP, hRP, rfl, hbP, hjP⟩ := S.back p' b2 j' hR hb hj
        exact ih P bP j' hRP hbP hjP he (fun hx => hn (hex P J hRP hx)) hRP
      · intro ho p' b2 j' hR hb hj he hn
        obtain ⟨P, bP, hRP, rfl, hbP, hjP⟩ := S.back p' b2 j' hR hb hj
        rw [h1 ho P bP j' hRP hbP hjP he (fun hx => hn (hex P J hRP hx))]
    · rw [he0] at hJ
      rw [hJ] at hd'
      exact src_dom (ih0 hRE0) hd'
  | @param q s v J k bJ hpz hJ0 hJq hbJ hk hE0 _ ih =>
    intro hRq
    obtain ⟨E0, u0, ⟨bE0, j0, hRE0, hbE0, hj0, he0, ha0⟩, hn0⟩ := hE0
    have hd' := S.dom J q hRq hJq
    rcases S.edge E0 bE0 j0 hRE0 hbE0 hj0 with ⟨hJc, -⟩ | ⟨hJi, -, bY, b', hbY, hb', hmv⟩
    · -- the join stays
      rw [he0] at hJc
      rw [hJc] at hd'
      have hRJ : Reach bl J := he0 ▸ Reach.jump hRE0 hbE0 hj0
      obtain ⟨bJ', hbJ', hpar'⟩ := S.par J bJ hRJ hJc hbJ
      refine Src.param hpz hJ0 hd' hbJ' (by rw [hpar']; exact hk)
        (hpar hpz J k E0 u0 ⟨bE0, j0, hRE0, hbE0, hj0, he0, ha0⟩ hn0 hJc) ?_
      intro E' u hE' hn
      obtain ⟨bE', j', hRE', hbE', hj', he', ha'⟩ := hE'
      obtain ⟨E, bE, hRE, rfl, hbE, hjE⟩ := S.back E' bE' j' hRE' hbE' hj'
      exact ih E u ⟨bE, j', hRE, hbE, hjE, he', ha'⟩ (fun hx => hn (hex E J hRE hx)) hRE
    · -- the join merged into `E0`: its parameter is the copy `%mov u0 s` there
      rw [he0] at hJi hbY
      rw [hbJ] at hbY
      cases hbY
      rw [hJi] at hd'
      exact Src.mov (S.reach E0 hRE0) hd' hb' (hmv k u0 s ha0 hk)
        (ih E0 u0 ⟨bE0, j0, hRE0, hbE0, hj0, he0, ha0⟩ hn0 hRE0)
  | @copy q s v J k E0 u0 bJ hcp hJ0 hJq hbJ hk hsig hE0 _ _ ih0 ih =>
    intro hRq
    obtain ⟨bE0, j0, hRE0, hbE0, hj0, he0, ha0⟩ := hE0
    have hd' := S.dom J q hRq hJq
    rcases S.edge E0 bE0 j0 hRE0 hbE0 hj0 with ⟨hJc, b0', hb0', hf0⟩ | ⟨hJi, -, bY, b', hbY, hb', hmv⟩
    · -- the join stays: COPY after (an edge after is an edge before, with its arguments)
      rw [he0] at hJc
      rw [hJc] at hd'
      have hRJ : Reach bl J := he0 ▸ Reach.jump hRE0 hbE0 hj0
      obtain ⟨bJ', hbJ', hpar'⟩ := S.par J bJ hRJ hJc hbJ
      refine Src.copy hcp hJ0 hd' hbJ' (by rw [hpar']; exact hk) ?_
        ⟨b0', j0, S.reach E0 hRE0, hb0', hf0.1 j0 hj0, he0, ha0⟩ (ih0 hRE0) ?_
      · intro E' hE'
        obtain ⟨bE', j', hRE', hbE', hj', he', ha'⟩ := hE'
        obtain ⟨E, bE, hRE, rfl, hbE, hjE⟩ := S.back E' bE' j' hRE' hbE' hj'
        exact hex E J hRE (hsig E ⟨bE, j', hRE, hbE, hjE, he', ha'⟩)
      · intro E' u hE' hn
        obtain ⟨bE', j', hRE', hbE', hj', he', ha'⟩ := hE'
        obtain ⟨E, bE, hRE, rfl, hbE, hjE⟩ := S.back E' bE' j' hRE' hbE' hj'
        exact ih E u ⟨bE, j', hRE, hbE, hjE, he', ha'⟩ (fun hx => hn (hex E J hRE hx)) hRE
    · -- the join merged into `E0`: its parameter is the copy `%mov u0 s` there (as for `param`)
      rw [he0] at hJi hbY
      rw [hbJ] at hbY
      cases hbY
      rw [hJi] at hd'
      exact Src.mov (S.reach E0 hRE0) hd' hb' (hmv k u0 s ha0 hk) (ih0 hRE0)

theorem KSim.knows (S : KSim bl bl' hd) {ex ex' : Nat → Nat → Prop} {one pz : Bool}
    (hex : ∀ P Y, Reach bl P → ex P Y → ex' (hd P) Y)
    (hpar : pz = true → ∀ J k E u, EdgeIn bl J k E (some u) → ¬ ex E J → hd J = J →
      ∃ E' u', EdgeIn bl' J k E' (some u') ∧ ¬ ex' E' J)
    {sig sig' : Nat → Prop}
    (hsig : ∀ E', sig' E' → ∃ E, sig E ∧ Reach bl E ∧ hd E = E') {c v : Nat}
    (h : Knows bl ex one pz cp sig c v) (hne : ∃ E', sig' E') : Knows bl' ex' one pz cp sig' c v := by
  cases one with
  | false =>
    intro E' hE'
    obtain ⟨E, hE, hRE, rfl⟩ := hsig E' hE'
    exact S.src hex hpar (h E hE) hRE
  | true =>
    obtain ⟨D, hD, hs⟩ := h
    obtain ⟨E1', hE1'⟩ := hne
    obtain ⟨E1, hE1, hRE1, -⟩ := hsig E1' hE1'
    have hRD := kg_dom_reach (hD E1 hE1) hRE1
    refine ⟨hd D, fun E' hE' => ?_, S.src hex hpar hs hRD⟩
    obtain ⟨E, hE, hRE, rfl⟩ := hsig E' hE'
    exact S.dom D E hRE (hD E hE)

/-- **A kid goes over** (see the header for the cases).  `hdK`, `hdE`: below the new block of a block
whose hop edge is excluded, every block has a kid and its edges are excluded (the level below). -/
theorem KSim.kidAt (S : KSim bl bl' hd) {ex ex' : Nat → Nat → Prop} {one pz : Bool}
    (hex : ∀ P Y, Reach bl P → ex P Y → ex' (hd P) Y)
    (hdK : ∀ P bP j, Reach bl P → HoonMap.get bl P = some bP → bP.fin = Termin.hop j → hd j.there = hd P →
      ex P j.there → ∀ G', Dom bl' (hd P) G' → KidAt bl' ex' one false cp G')
    (hdE : ∀ P bP j, Reach bl P → HoonMap.get bl P = some bP → bP.fin = Termin.hop j → hd j.there = hd P →
      ex P j.there → ∀ G' Y', Dom bl' (hd P) G' → ex' G' Y')
    (hpar : pz = true → ∀ J k E u, EdgeIn bl J k E (some u) → ¬ ex E J → hd J = J →
      ∃ E' u', EdgeIn bl' J k E' (some u') ∧ ¬ ex' E' J)
    {G : Nat} (h : KidAt bl ex one pz cp G) (hRG : Reach bl G) : KidAt bl' ex' one pz cp (hd G) := by
  have kfz : ∀ X, KidAt bl' ex' one false cp X → KidAt bl' ex' one pz cp X := fun X h =>
    kidAt_mono (fun _ _ _ h => h) (fun h => h) (fun h => absurd h Bool.false_ne_true) id h
  by_cases hKA : KidAt bl' ex' one pz cp (hd G)
  · exact hKA
  have hKA' : ¬ KidAt bl' ex' one false cp (hd G) := fun h => hKA (kfz _ h)
  obtain ⟨K, hKG, hk | hk | ⟨hK0, hRK, hKe⟩⟩ := h
  · -- DIRECT
    obtain ⟨q, bq, s, v, hRq, hbq, hO, hT, hs⟩ := hk
    obtain ⟨hK, b', hb', hf⟩ := S.test hRq hbq hT
    have hd' := (S.keptDom hex hdK hdE hRG hKG).resolve_right hKA'
    rw [hK] at hd'
    exact ⟨K, hd', Or.inl ⟨hd q, b', s, v, S.reach q hRq, hb', S.onlyPred hex hO, hf,
      S.src hex hpar hs hRq⟩⟩
  · -- COPY
    obtain ⟨q, bq, s, v, J, bJ, k, hJ0, hRq, hbq, hO, hT, hdJ, hbJ, hk, hval, hsig⟩ := hk
    obtain ⟨hK, bq', hbq', hfq⟩ := S.test hRq hbq hT
    have hdKG := (S.keptDom hex hdK hdE hRG hKG).resolve_right hKA'
    rw [hK] at hdKG
    have hRJ : Reach bl J := kg_dom_reach hdJ hRq
    have hTq : TestSide true s (1 - v) K bq'.fin := hfq
    obtain ⟨P, bP, j, hRP, hbP, hj, hjJ⟩ := kg_reach_pred hRJ hJ0
    have hdJq := S.dom J q hRq hdJ
    rcases S.edge P bP j hRP hbP hj with ⟨hJc, -⟩ | ⟨hJi, hfP, bY, b', hbY, hb', hmv⟩
    · -- the join stays: COPY after
      rw [hjJ] at hJc
      rw [hJc] at hdJq
      obtain ⟨bJ', hbJ', hpJ⟩ := S.par J bJ hRJ hJc hbJ
      refine ⟨K, hdKG, Or.inr (Or.inl ⟨hd q, bq', s, v, J, bJ', k, hJ0, S.reach q hRq, hbq',
        S.onlyPred hex hO, hTq, hdJq, hbJ', by rw [hpJ]; exact hk, ?_, ?_⟩)⟩
      · intro E' u hE' hn
        obtain ⟨bE', j', hRE', hbE', hj', he', ha'⟩ := hE'
        obtain ⟨E, bE, hRE, rfl, hbE, hjE⟩ := S.back E' bE' j' hRE' hbE' hj'
        exact S.src hex hpar (hval E u ⟨bE, j', hRE, hbE, hjE, he', ha'⟩ fun hx => hn (hex E J hRE hx)) hRE
      · have hsig' : ∀ E', EdgeIn bl' J k E' none → ∃ E, EdgeIn bl J k E none ∧ Reach bl E ∧ hd E = E' := by
          intro E' hE'
          obtain ⟨bE', j', hRE', hbE', hj', he', ha'⟩ := hE'
          obtain ⟨E, bE, hRE, rfl, hbE, hjE⟩ := S.back E' bE' j' hRE' hbE' hj'
          exact ⟨E, ⟨bE, j', hRE, hbE, hjE, he', ha'⟩, hRE, rfl⟩
        by_cases hne : ∃ E', EdgeIn bl' J k E' none ∧ ¬ ex' E' J
        · rcases hsig with h0 | ⟨L, X, bX, c, w, hL, hOX, hRX, hJX, hbX, hTX, hkn⟩
          · obtain ⟨E', hE', hn⟩ := hne
            obtain ⟨E, hE, hRE, rfl⟩ := hsig' E' hE'
            exact absurd (hex E J hRE (h0 E hE)) hn
          · obtain ⟨hL', bX', hbX', hfX⟩ := S.test hRX hbX hTX
            have hdL := (S.keptDom hex hdK hdE hRG hL).resolve_right hKA'
            rw [hL'] at hdL
            have hdJX := S.dom J X hRX hJX
            rw [hJc] at hdJX
            refine Or.inr ⟨L, hd X, bX', c, w, hdL, S.onlyPred hex hOX, S.reach X hRX, hdJX, hbX',
              hfX, ?_⟩
            refine S.knows hex hpar (fun E' hE' => ?_) hkn (hne.imp fun _ h => h)
            obtain ⟨E, hE, hRE, rfl⟩ := hsig' E' hE'.1
            exact ⟨E, ⟨hE, fun hx => hE'.2 (hex E J hRE hx)⟩, hRE, rfl⟩
        · exact Or.inl fun E' hE' => Classical.byContradiction fun hn => hne ⟨E', hE', hn⟩
    · -- the join merged into its one hop predecessor `P`
      rw [hjJ] at hJi hbY
      rw [hbJ] at hbY
      cases hbY
      rw [hJi] at hdJq
      have hEP : EdgeIn bl J k P ((j.args[k]?).join) := ⟨bP, j, hRP, hbP, hj, hjJ, rfl⟩
      have hxJ : ex P J → ex P j.there := fun h => by rw [hjJ]; exact h
      by_cases hx : ex P J
      · -- ORPHAN after: the kid's predecessor is below `P`, which is dead
        obtain ⟨⟨jq, hjq, heq⟩, -⟩ := kg_side_jmp hT
        refine ⟨K, hdKG, Or.inr (Or.inr ⟨heq ▸ S.zero q bq jq hRq hbq hjq,
          hK ▸ S.reach K (heq ▸ Reach.jump hRq hbq hjq), fun p' b2 j' hR hb hj' he => ?_⟩)⟩
        obtain ⟨P', bP', hRP', rfl, hbP', hjP'⟩ := S.back p' b2 j' hR hb hj'
        by_cases hx' : ex P' K
        · exact hex P' K hRP' hx'
        · rw [hO P' bP' j' hRP' hbP' hjP' he hx']
          exact hdE P bP j hRP hbP hfP (by rw [hjJ]; exact hJi) (hxJ hx) (hd q) K hdJq
      · cases ha : (j.args[k]?).join with
        | some u =>
          -- DIRECT after, through the copy `%mov u s` (`witHop`)
          have hsu := hval P u (by rw [← ha]; exact hEP) hx
          have hs' : Src bl' ex' one pz cp (hd q) s v :=
            Src.mov (S.reach P hRP) hdJq hb' (hmv k u s ha hk) (S.src hex hpar hsu hRP)
          exact ⟨K, hdKG, Or.inl ⟨hd q, bq', s, v, S.reach q hRq, hbq', S.onlyPred hex hO, hTq, hs'⟩⟩
        | none =>
          -- the guard's test kid, DIRECT after: the knower above `P` dominates the guard's test
          have hEP' : EdgeIn bl J k P none := by rw [← ha]; exact hEP
          rcases hsig with h0 | ⟨L, X, bX, c, w, hL, hOX, hRX, hJX, hbX, hTX, hkn⟩
          · exact absurd (h0 P hEP') hx
          · have hkP : ∃ D, Reach bl D ∧ Dom bl D P ∧ Src bl ex one pz cp D c (1 - w) := by
              cases one with
              | false => exact ⟨P, hRP, fun π _ => List.mem_cons_self, hkn P ⟨hEP', hx⟩⟩
              | true =>
                obtain ⟨D, hD, hs⟩ := hkn
                exact ⟨D, kg_dom_reach (hD P ⟨hEP', hx⟩) hRP, hD P ⟨hEP', hx⟩, hs⟩
            obtain ⟨D, hRD, hDP, hsD⟩ := hkP
            obtain ⟨hL', bX', hbX', hfX⟩ := S.test hRX hbX hTX
            have hdL := (S.keptDom hex hdK hdE hRG hL).resolve_right hKA'
            rw [hL'] at hdL
            have hdJX := S.dom J X hRX hJX
            rw [hJi] at hdJX
            have hsX : Src bl' ex' one pz cp (hd X) c (1 - w) :=
              src_dom (S.src hex hpar hsD hRD) (kg_dom_trans (S.dom D P hRP hDP) hdJX)
            have hw1 : w ≤ 1 := kg_side_le hTX
            refine ⟨L, hdL, Or.inl ⟨hd X, bX', c, 1 - w, S.reach X hRX, hbX', S.onlyPred hex hOX, ?_, hsX⟩⟩
            rw [show 1 - (1 - w) = w by omega]; exact hfX
  · -- ORPHAN
    obtain ⟨P, bP, j, hRP, hbP, hj, hjK⟩ := kg_reach_pred hRK hK0
    have hd' := (S.keptDom hex hdK hdE hRG hKG).resolve_right hKA'
    rcases S.edge P bP j hRP hbP hj with ⟨hKc, -⟩ | ⟨hKi, hfP, -⟩
    · rw [hjK] at hKc
      rw [hKc] at hd'
      refine ⟨K, hd', Or.inr (Or.inr ⟨hK0, hKc ▸ S.reach K hRK, fun p' b2 j' hR hb hj' he => ?_⟩)⟩
      obtain ⟨P', bP', hRP', rfl, hbP', hjP'⟩ := S.back p' b2 j' hR hb hj'
      exact hex P' K hRP' (hKe P' bP' j' hRP' hbP' hjP' he)
    · rw [hjK] at hKi
      rw [hKi] at hd'
      exact kfz _ (kidAt_dom (hdK P bP j hRP hbP hfP (by rw [hjK]; exact hKi)
        (by rw [hjK]; exact hKe P bP j hRP hbP hj hjK) (hd P) (fun _ _ => List.mem_cons_self)) hd')

/-- **Level by level**: an edge excluded at level `k` before is excluded at level `k` after, a kid of level `k`
goes over, and below the new block of a block whose hop edge is excluded at level `k`, every block has a kid of
level `k` and its edges excluded (track O50k: the COPY guard as an edge goes over as `KSim.kidAt`'s COPY case:
the join stays and so does the clause, or the join merges into its one hop predecessor and `P`'s test is
decided after, or the kid is one after). -/
theorem KSim.levels (S : KSim bl bl' hd) {one : Bool} : ∀ k,
    (∀ P Y, Reach bl P → ExN bl one cp ge k P Y → ExN bl' one cp ge k (hd P) Y) ∧
    (∀ G, Reach bl G → KidAt bl (ExN bl one cp ge k) one false cp G →
      KidAt bl' (ExN bl' one cp ge k) one false cp (hd G)) ∧
    (∀ P bP j, Reach bl P → HoonMap.get bl P = some bP → bP.fin = Termin.hop j → ExN bl one cp ge k P j.there →
      ∀ G', Dom bl' (hd P) G' → KidAt bl' (ExN bl' one cp ge k) one false cp G' ∧ ∀ Y', ExN bl' one cp ge k G' Y')
  | 0 => ⟨fun _ _ _ h => h.elim, fun G hRG h =>
      S.kidAt (fun _ _ _ h => h.elim) (fun _ _ _ _ _ _ _ h => h.elim) (fun _ _ _ _ _ _ _ h => h.elim)
        (fun h => absurd h Bool.false_ne_true) h hRG, fun _ _ _ _ _ _ h => h.elim⟩
  | k + 1 => by
    obtain ⟨ihE, ihK, ihD⟩ := S.levels k
    have hpar : false = true → ∀ J i E u, EdgeIn bl J i E (some u) → ¬ ExN bl one cp ge k E J → hd J = J →
        ∃ E' u', EdgeIn bl' J i E' (some u') ∧ ¬ ExN bl' one cp ge k E' J := fun h => absurd h Bool.false_ne_true
    have hD1 : ∀ P bP j, Reach bl P → HoonMap.get bl P = some bP → bP.fin = Termin.hop j →
        ExN bl one cp ge (k + 1) P j.there → ∀ G', Dom bl' (hd P) G' →
        KidAt bl' (ExN bl' one cp ge (k + 1)) one false cp G' ∧ ∀ Y', ExN bl' one cp ge (k + 1) G' Y' := by
      intro P bP j hRP hbP hf hx G' hd'
      have hK := kidAt_dom (ihK P hRP (kg_dead_hop hx hbP hf)) (dom_kept hd')
      exact ⟨kidAt_mono (fun P Y _ => exN_succ k P Y) (fun h => h) (fun h => absurd h Bool.false_ne_true) id hK,
        fun _ => Or.inl hK⟩
    have hdK : ∀ P bP j, Reach bl P → HoonMap.get bl P = some bP → bP.fin = Termin.hop j → hd j.there = hd P →
        ExN bl one cp ge k P j.there → ∀ G', Dom bl' (hd P) G' → KidAt bl' (ExN bl' one cp ge k) one false cp G' :=
      fun P bP j a b c _ e G' f => (ihD P bP j a b c e G' f).1
    have hdE : ∀ P bP j, Reach bl P → HoonMap.get bl P = some bP → bP.fin = Termin.hop j → hd j.there = hd P →
        ExN bl one cp ge k P j.there → ∀ G' Y', Dom bl' (hd P) G' → ExN bl' one cp ge k G' Y' :=
      fun P bP j a b c _ e G' Y' f => (ihD P bP j a b c e G' f).2 Y'
    have hE : ∀ P Y, Reach bl P → ExN bl one cp ge (k + 1) P Y → ExN bl' one cp ge (k + 1) (hd P) Y := by
      intro P Y hRP h
      rcases h with h | ⟨bP, r, d, hR, hb, hT, hs⟩ | ⟨hge, hG⟩
      · exact Or.inl (ihK P hRP h)
      · obtain ⟨-, b', hb', hf⟩ := S.test hR hb hT
        exact Or.inr (Or.inl ⟨b', r, d, S.reach P hR, hb', hf, S.src ihE hpar hs hR⟩)
      -- the COPY guard as an edge
      obtain ⟨bP, r, d, K, q, bq, s, v, J, bJ, kk, hR, hb, hT, hdK0, hJ0, hRq, hbq, hO, hcut, hdJ, hdJP, hbJ, hk,
        hval, hkn⟩ := hG
      by_cases hKA : KidAt bl' (ExN bl' one cp ge k) one false cp (hd P)
      · exact Or.inl hKA
      obtain ⟨-, b', hb', hf⟩ := S.test hR hb hT
      obtain ⟨hK, bq', hbq', hfq⟩ := S.test hRq hbq hcut
      have hdKP := (S.keptDom ihE hdK hdE hR hdK0).resolve_right hKA
      rw [hK] at hdKP
      have hRJ : Reach bl J := kg_dom_reach hdJ hRq
      obtain ⟨P0, bP0, j, hRP0, hbP0, hj, hjJ⟩ := kg_reach_pred hRJ hJ0
      have hdJq := S.dom J q hRq hdJ
      have hdJP' := S.dom J P hR hdJP
      rcases S.edge P0 bP0 j hRP0 hbP0 hj with ⟨hJc, -⟩ | ⟨hJi, hfP, bY, b2, hbY, hb2, hmv⟩
      · -- the join stays: the clause after, or a COPY kid after (no kept `~` edge left)
        rw [hjJ] at hJc
        rw [hJc] at hdJq hdJP'
        obtain ⟨bJ', hbJ', hpJ⟩ := S.par J bJ hRJ hJc hbJ
        have hval' : ∀ E' u, EdgeIn bl' J kk E' (some u) → ¬ ExN bl' one cp ge k E' J →
            Src bl' (ExN bl' one cp ge k) one false cp E' u v := by
          intro E' u hE' hn
          obtain ⟨bE', j', hRE', hbE', hj', he', ha'⟩ := hE'
          obtain ⟨E, bE, hRE, rfl, hbE, hjE⟩ := S.back E' bE' j' hRE' hbE' hj'
          exact S.src ihE hpar (hval E u ⟨bE, j', hRE, hbE, hjE, he', ha'⟩ fun hx => hn (ihE E J hRE hx)) hRE
        have hk' : bJ'.par[kk]? = some s := by rw [hpJ]; exact hk
        by_cases hne : ∃ E', EdgeIn bl' J kk E' none ∧ ¬ ExN bl' one cp ge k E' J
        · refine Or.inr (Or.inr ⟨hge, b', r, d, K, hd q, bq', s, v, J, bJ', kk, S.reach P hR, hb', hf, hdKP, hJ0,
            S.reach q hRq, hbq', S.onlyPred ihE hO, hfq, hdJq, hdJP', hbJ', hk', hval', ?_⟩)
          refine S.knows ihE hpar (fun E' hE' => ?_) hkn (hne.imp fun _ h => h)
          obtain ⟨bE', j', hRE', hbE', hj', he', ha'⟩ := hE'.1
          obtain ⟨E, bE, hRE, rfl, hbE, hjE⟩ := S.back E' bE' j' hRE' hbE' hj'
          exact ⟨E, ⟨⟨bE, j', hRE, hbE, hjE, he', ha'⟩, fun hx => hE'.2 (ihE E J hRE hx)⟩, hRE, rfl⟩
        · exact absurd ⟨K, hdKP, Or.inr (Or.inl ⟨hd q, bq', s, v, J, bJ', kk, hJ0, S.reach q hRq, hbq',
            S.onlyPred ihE hO, hfq, hdJq, hbJ', hk', hval',
            Or.inl fun E' hE' => Classical.byContradiction fun hn => hne ⟨E', hE', hn⟩⟩)⟩ hKA
      · -- the join merged into its one hop predecessor `P0`
        rw [hjJ] at hJi hbY
        rw [hbJ] at hbY
        cases hbY
        rw [hJi] at hdJq hdJP'
        have hEP : EdgeIn bl J kk P0 ((j.args[kk]?).join) := ⟨bP0, j, hRP0, hbP0, hj, hjJ, rfl⟩
        by_cases hx : ExN bl one cp ge k P0 J
        · -- ORPHAN after: the kid's predecessor is below `P0`, which is dead
          obtain ⟨⟨jq, hjq, heq⟩, -⟩ := kg_side_jmp hcut
          refine absurd ⟨K, hdKP, Or.inr (Or.inr ⟨heq ▸ S.zero q bq jq hRq hbq hjq,
            hK ▸ S.reach K (heq ▸ Reach.jump hRq hbq hjq), fun p' b3 j' hR' hb3 hj' he => ?_⟩)⟩ hKA
          obtain ⟨P', bP', hRP', rfl, hbP', hjP'⟩ := S.back p' b3 j' hR' hb3 hj'
          by_cases hx' : ExN bl one cp ge k P' K
          · exact ihE P' K hRP' hx'
          · rw [hO P' bP' j' hRP' hbP' hjP' he hx']
            exact hdE P0 bP0 j hRP0 hbP0 hfP (by rw [hjJ]; exact hJi) (by rw [hjJ]; exact hx) (hd q) K hdJq
        · cases ha : (j.args[kk]?).join with
          | some u =>
            -- DIRECT after, through the copy `%mov u s`
            have hsu := hval P0 u (by rw [← ha]; exact hEP) hx
            exact absurd ⟨K, hdKP, Or.inl ⟨hd q, bq', s, v, S.reach q hRq, hbq', S.onlyPred ihE hO, hfq,
              Src.mov (S.reach P0 hRP0) hdJq hb2 (hmv kk u s ha hk) (S.src ihE hpar hsu hRP0)⟩⟩ hKA
          | none =>
            -- the knower above `P0` dominates `P`: its test is decided after
            have hEP' : EdgeIn bl J kk P0 none := by rw [← ha]; exact hEP
            have hkP : ∃ D, Reach bl D ∧ Dom bl D P0 ∧ Src bl (ExN bl one cp ge k) one false cp D r (1 - d) := by
              cases one with
              | false => exact ⟨P0, hRP0, fun π _ => List.mem_cons_self, hkn P0 ⟨hEP', hx⟩⟩
              | true =>
                obtain ⟨D, hD, hs⟩ := hkn
                exact ⟨D, kg_dom_reach (hD P0 ⟨hEP', hx⟩) hRP0, hD P0 ⟨hEP', hx⟩, hs⟩
            obtain ⟨D, hRD, hDP, hsD⟩ := hkP
            exact Or.inr (Or.inl ⟨b', r, d, S.reach P hR, hb', hf,
              src_dom (S.src ihE hpar hsD hRD) (kg_dom_trans (S.dom D P0 hRP0 hDP) hdJP')⟩)
    refine ⟨hE, fun G hRG h => S.kidAt hE (fun P bP j a b c _ e G' f => (hD1 P bP j a b c e G' f).1)
      (fun P bP j a b c _ e G' Y' f => (hD1 P bP j a b c e G' f).2 Y') (fun h => absurd h Bool.false_ne_true) h hRG,
      hD1⟩

/-- **`KidGate` goes over**, in either mode (so the pass form `KidPass` does). -/
theorem KSim.kidGate (S : KSim bl bl' hd) {one : Bool} {n : Nat}
    (hbad : ∀ B', Reach bl' B' → BadAt n bl' B' → ∃ m, Reach bl m ∧ hd m = B' ∧ BadAt n bl m)
    (h : KidGate one cp n bl) : KidGate one cp n bl' := by
  intro B' hR hB
  obtain ⟨m, hRm, rfl, hBm⟩ := hbad B' hR hB
  obtain ⟨k, hk⟩ := h m hRm hBm
  cases k with
  | zero => exact hk.elim
  | succ k => exact ⟨k + 1, (S.levels k).2.1 m hRm hk⟩

end

#check @KSim
#check @FinSim
#check @FinSim.of_eq
#check @KSim.src
#check @KSim.kidAt
#check @KSim.dom
#check @KSim.keptDom
#check @KSim.levels
#check @KSim.kidGate
#check @kidAt_dom
#check @exN_succ
#check @kg_dead_hop
#check @kg_reach_pred
#check @kg_dom_reach

end Opt
end SkaModel
end Formalization
