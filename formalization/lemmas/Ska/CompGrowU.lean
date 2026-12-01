import lemmas.Ska.CompNestFinal

/-!
# Growing the state when blocks may hop up

The code of `%6` under a goal `%next` has blocks that hop up: the fork
blocks `o0` and `o1` of `+fork-sure` hop to the join `barg`, which is
allocated after them.  `Grow` asks every new block to jump down, so it does
not hold of such runs.  `GrowU` is `Grow` in which a new block may also hop
up, to a label of the state whose block does not hop up (`JumpsU`), and in
which every jump down to a block that hops up, to `t`, comes from a label
above `t`.

`UpBelow g`: every block of `g` that hops up hops to a label below `g.bo`.
It holds of the empty state, and `GrowU` keeps it (`GrowU.up`).  From it,
every `Grow` is a `GrowU` (`Grow.toU`): a new block that jumps down to an
old block that hops up jumps to a label below the start, so above the
block's target.

`downRk_of_growU`: the blocks of a state that grew from the empty state go
down in the rank `upRk`, which is `3 t + 1` at a block that hops up to `t`
and `3 k` at any other label `k`.  So `toStraight_entryR` applies.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- The block at `u` hops up, to `t`. -/
def UpAt (bl : Map Blob) (u t : Nat) : Prop :=
  ∃ b j, HoonMap.get bl u = some b ∧ b.fin = Termin.hop j ∧ j.there = t ∧ u < t

/-- Every block of `g` that hops up hops to a label below `g.bo`. -/
def UpBelow (g : Gen Map) : Prop := ∀ u t, UpAt g.blocks u t → t < g.bo

/-- The jumps of the terminator `fin` of a block at `k`: down, to a label
whose block, if it hops up, hops below `k`; or a hop up, to a label below
`bo` whose block does not hop up. -/
def JumpsU (bl : Map Blob) (bo k : Nat) (fin : Termin) : Prop :=
  ∀ j ∈ finJumps fin, 1 ≤ j.there ∧
    ((j.there < k ∧ ∀ t, UpAt bl j.there t → t < k) ∨
     (fin = Termin.hop j ∧ k < j.there ∧ j.there < bo ∧ ∀ t, ¬ UpAt bl j.there t))

/-- **`g'` grew from `g`, with hops up.** -/
structure GrowU (g g' : Gen Map) : Prop where
  bo : g.bo ≤ g'.bo
  drop : g'.drop = g.drop
  keep : ∀ k b, k < g.bo → HoonMap.get g.blocks k = some b →
    ∃ b', HoonMap.get g'.blocks k = some b' ∧ b'.par = b.par ∧ b'.fin = b.fin
  new : ∀ k b', HoonMap.get g'.blocks k = some b' →
    (∃ b, HoonMap.get g.blocks k = some b ∧ b'.par = b.par ∧ b'.fin = b.fin) ∨
    (g.bo ≤ k ∧ k < g'.bo ∧ JumpsU g'.blocks g'.bo k b'.fin)

theorem GrowU.refl (g : Gen Map) : GrowU g g :=
  ⟨Nat.le_refl _, rfl, fun _ b _ hb => ⟨b, hb, rfl, rfl⟩, fun _ b hb => Or.inl ⟨b, hb, rfl, rfl⟩⟩

/-- Below the old `bo`, which blocks hop up does not change. -/
theorem GrowU.upAt_iff {g g' : Gen Map} (hg : GrowU g g') {x t : Nat} (hx : x < g.bo) :
    UpAt g'.blocks x t ↔ UpAt g.blocks x t := by
  constructor
  · rintro ⟨b, j, hb, hf, ht, hlt⟩
    rcases hg.new x b hb with ⟨b0, h0, _, f0⟩ | ⟨l, _, _⟩
    · exact ⟨b0, j, h0, f0.symm.trans hf, ht, hlt⟩
    · omega
  · rintro ⟨b, j, hb, hf, ht, hlt⟩
    obtain ⟨b', hb', _, f'⟩ := hg.keep x b hx hb
    exact ⟨b', j, hb', f'.trans hf, ht, hlt⟩

theorem JumpsU.mono {g g' : Gen Map} (hg : GrowU g g') {k : Nat} {fin : Termin} (hk : k < g.bo)
    (h : JumpsU g.blocks g.bo k fin) : JumpsU g'.blocks g'.bo k fin := by
  intro j hj
  obtain ⟨h1, h2⟩ := h j hj
  refine ⟨h1, ?_⟩
  rcases h2 with ⟨a, b⟩ | ⟨a, b, c, d⟩
  · exact Or.inl ⟨a, fun t ht => b t ((hg.upAt_iff (by omega)).mp ht)⟩
  · exact Or.inr ⟨a, b, Nat.lt_of_lt_of_le c hg.bo, fun t ht => d t ((hg.upAt_iff c).mp ht)⟩

theorem GrowU.trans {g0 g1 g2 : Gen Map} (a : GrowU g0 g1) (b : GrowU g1 g2) : GrowU g0 g2 where
  bo := Nat.le_trans a.bo b.bo
  drop := b.drop.trans a.drop
  keep := fun k x hk hx => by
    obtain ⟨x1, h1, p1, f1⟩ := a.keep k x hk hx
    obtain ⟨x2, h2, p2, f2⟩ := b.keep k x1 (Nat.lt_of_lt_of_le hk a.bo) h1
    exact ⟨x2, h2, p2.trans p1, f2.trans f1⟩
  new := fun k x hx => by
    rcases b.new k x hx with ⟨x1, h1, p1, f1⟩ | ⟨l, u, j⟩
    · rcases a.new k x1 h1 with ⟨x0, h0, p0, f0⟩ | ⟨l', u', j'⟩
      · exact Or.inl ⟨x0, h0, p1.trans p0, f1.trans f0⟩
      · exact Or.inr ⟨l', Nat.lt_of_lt_of_le u' b.bo, by rw [f1]; exact j'.mono b u'⟩
    · exact Or.inr ⟨Nat.le_trans a.bo l, u, j⟩

/-- **`GrowU` keeps `UpBelow`.** -/
theorem GrowU.up {g g' : Gen Map} (hg : GrowU g g') (hu : UpBelow g) : UpBelow g' := by
  rintro u t ⟨b, j, hb, hf, ht, hlt⟩
  rcases hg.new u b hb with ⟨b0, h0, _, f0⟩ | ⟨_, _, J⟩
  · exact Nat.lt_of_lt_of_le (hu u t ⟨b0, j, h0, f0.symm.trans hf, ht, hlt⟩) hg.bo
  · obtain ⟨_, h2⟩ := J j (by rw [hf]; simp [finJumps])
    rcases h2 with ⟨a, _⟩ | ⟨_, _, c, _⟩
    · omega
    · omega

/-- **Every `Grow` from a state with `UpBelow` is a `GrowU`.** -/
theorem Grow.toU {g g' : Gen Map} (hg : Grow g g') (hu : UpBelow g) : GrowU g g' := by
  refine ⟨hg.bo, hg.drop, hg.keep, fun k b' hb => ?_⟩
  rcases hg.new k b' hb with old | ⟨l, u, J⟩
  · exact Or.inl old
  · refine Or.inr ⟨l, u, fun jj hjj => ⟨(J jj hjj).1, Or.inl ⟨(J jj hjj).2, fun t ht => ?_⟩⟩⟩
    obtain ⟨b2, j2, hb2, hf2, ht2, hlt2⟩ := ht
    rcases hg.new _ b2 hb2 with ⟨b0, h0, _, f0⟩ | ⟨_, _, jb⟩
    · exact Nat.lt_of_lt_of_le (hu _ t ⟨b0, j2, h0, f0.symm.trans hf2, ht2, hlt2⟩) l
    · have := (jb j2 (by rw [hf2]; simp [finJumps])).2
      omega

/-- A state with the same blocks. -/
theorem growU_same {g g' : Gen Map} (hbo : g'.bo = g.bo) (hd : g'.drop = g.drop)
    (hb : ∀ k, HoonMap.get g'.blocks k = HoonMap.get g.blocks k) : GrowU g g' :=
  ⟨Nat.le_of_eq hbo.symm, hd, fun k b _ h => ⟨b, (hb k).trans h, rfl, rfl⟩,
    fun k b h => Or.inl ⟨b, (hb k).symm.trans h, rfl, rfl⟩⟩

/-- `GrowU` from the blocks: the old ones stay, and each new one is at a new
label and jumps as `JumpsU` says. -/
theorem growU_of {g g' : Gen Map} (hbo : g.bo ≤ g'.bo) (hd : g'.drop = g.drop)
    (hk : ∀ k, (k < g.bo ∨ g'.bo ≤ k) → HoonMap.get g'.blocks k = HoonMap.get g.blocks k)
    (hn : ∀ k b', g.bo ≤ k → k < g'.bo → HoonMap.get g'.blocks k = some b' → JumpsU g'.blocks g'.bo k b'.fin) :
    GrowU g g' := by
  refine ⟨hbo, hd, fun k b hk' h => ⟨b, (hk k (Or.inl hk')).trans h, rfl, rfl⟩, fun k b' h => ?_⟩
  by_cases e : k < g.bo ∨ g'.bo ≤ k
  · exact Or.inl ⟨b', (hk k e).symm.trans h, rfl, rfl⟩
  · exact Or.inr ⟨by omega, by omega, hn k b' (by omega) (by omega) h⟩

/-! ## The rank -/

/-- **The rank of a label**: `3 t + 1` if its block hops up to `t`, and
`3 k` otherwise. -/
def upRk (bl : Map Blob) (k : Nat) : Nat :=
  match HoonMap.get bl k with
  | some ⟨_, _, Termin.hop j⟩ => if k < j.there then 3 * j.there + 1 else 3 * k
  | _ => 3 * k

theorem upRk_up {bl : Map Blob} {k t : Nat} (h : UpAt bl k t) : upRk bl k = 3 * t + 1 := by
  obtain ⟨⟨p, bd, f⟩, j, hb, hf, rfl, hlt⟩ := h
  simp only at hf; subst hf
  unfold upRk; rw [hb]; simp [hlt]

theorem upRk_not {bl : Map Blob} {k : Nat} (h : ∀ t, ¬ UpAt bl k t) : upRk bl k = 3 * k := by
  unfold upRk
  split
  · rename_i p bd j hb
    split
    · rename_i hlt
      exact absurd ⟨_, j, hb, rfl, rfl, hlt⟩ (h j.there)
    · rfl
  · rfl

/-- **A block that jumps as `JumpsU` says goes down in the rank `upRk`.** -/
theorem upRk_lt_of_jumpsU {bl : Map Blob} {bo k : Nat} {b : Blob} (hk : HoonMap.get bl k = some b)
    (J : JumpsU bl bo k b.fin) : ∀ j ∈ finJumps b.fin, 1 ≤ j.there ∧ upRk bl j.there < upRk bl k := by
  intro j hj
  obtain ⟨h1, h2⟩ := J j hj
  refine ⟨h1, ?_⟩
  by_cases hup : ∃ t, UpAt bl k t
  · obtain ⟨t, ht⟩ := hup
    rw [upRk_up ht]
    obtain ⟨b', j', hb', hf', ht', hlt'⟩ := ht
    rw [hk] at hb'; cases hb'
    rw [hf'] at hj; simp only [finJumps, List.mem_singleton] at hj; subst hj
    rcases h2 with ⟨a, _⟩ | ⟨_, _, _, d⟩
    · omega
    · rw [upRk_not d]; omega
  · rw [upRk_not (fun t ht => hup ⟨t, ht⟩)]
    rcases h2 with ⟨a, d⟩ | ⟨hf, hlt, _, _⟩
    · by_cases hup2 : ∃ t, UpAt bl j.there t
      · obtain ⟨t, ht⟩ := hup2
        rw [upRk_up ht]; have := d t ht; omega
      · rw [upRk_not (fun t ht => hup2 ⟨t, ht⟩)]; omega
    · exact absurd ⟨_, ⟨b, j, hk, hf, rfl, hlt⟩⟩ hup

/-- **The blocks of a state that grew from one without blocks go down in
the rank `upRk`.** -/
theorem downRk_of_growU {g0 g : Gen Map} (hg : GrowU g0 g) (h0 : ∀ k, HoonMap.get g0.blocks k = Option.none)
    (hb0 : 1 ≤ g0.bo) : DownRk (upRk g.blocks) g.blocks := by
  intro k b hk
  rcases hg.new k b hk with ⟨b0, h0', _⟩ | ⟨l, _, J⟩
  · rw [h0 k] at h0'; cases h0'
  exact ⟨by omega, upRk_lt_of_jumpsU hk J⟩

/-- Blocks with the terminators of blocks that go down in a rank go down in
it. -/
theorem downRk_of_fins {ρ : Nat → Nat} {bs bs' : Map Blob} (hd : DownRk ρ bs)
    (h : ∀ k b', HoonMap.get bs' k = some b' → ∃ b, HoonMap.get bs k = some b ∧ b'.fin = b.fin) :
    DownRk ρ bs' := by
  intro k b' hk
  obtain ⟨b, hb, hf⟩ := h k b' hk
  rw [hf]; exact hd k b hb

theorem upBelow_gen0 : UpBelow (gen0 : Gen Map) := by
  rintro u t ⟨b, j, hb, _⟩
  simp [gen0, HoonMap.get_empty] at hb

/-- The ranked fact the final pass needs, from a run that starts at `gen0`. -/
theorem downRk_gen0 {g : Gen Map} (hg : GrowU gen0 g) : DownRk (upRk g.blocks) g.blocks :=
  downRk_of_growU hg (fun k => by simp [gen0, HoonMap.get_empty]) (by simp [gen0])

/-! ## The steps -/

theorem growU_emit {g : Gen Map} {b : Blob} (h : JumpsBelow b.fin g.bo) (hu : UpBelow g) :
    GrowU g (g.emitted b) := (grow_emit h).toU hu

theorem growU_addOps {o : Nat} {ops : List Pole} {g g' : Gen Map} {u : Unit}
    (h : addOps o ops g = some (u, g')) (hu : UpBelow g) : GrowU g g' := (grow_addOps h).toU hu

/-! ## Growing in some rank (phase F of `%6`)

`JumpsU` is false of a run that re-points a lazy block (C16, the `#guard`s
of `CompGenClassCheckX.lean`): in `[7 p q]` a block of `q` jumps down to a
lazy block of `q` that `p`'s `+fork` re-points to hop up, above it.  What
stays true is that the blocks have no cycle: they go down in SOME rank
(after the hop up, the path goes down to the block that got the old body).
`Ranked g`: the blocks of `g` go down in some rank and jump below `g.bo`.
`GrowR` is `GrowU` with `JumpsU` replaced by that measure: a new block jumps
below the new `bo`, and the run keeps `Ranked`.  It is transitive, every
`GrowU` is one (`GrowU.toR`, in the rank `upRk` above the old ranks), and
from the empty state it gives the ranked fact the final pass needs
(`ranked_gen0`; checked on the real compiler: `tools/hoon/fragfdump.py`). -/

/-- **The blocks of `g` go down in some rank, and jump below `g.bo`.** -/
def Ranked (g : Gen Map) : Prop :=
  1 ≤ g.bo ∧ (∃ ρ : Nat → Nat, DownRk ρ g.blocks) ∧
    ∀ k b, HoonMap.get g.blocks k = some b → ∀ j ∈ finJumps b.fin, j.there < g.bo

theorem ranked_gen0 : Ranked (gen0 : Gen Map) :=
  ⟨by simp [gen0], ⟨id, fun k b hk => by simp [gen0, HoonMap.get_empty] at hk⟩,
    fun k b hk => by simp [gen0, HoonMap.get_empty] at hk⟩

theorem Ranked.up {g : Gen Map} (h : Ranked g) : UpBelow g := by
  rintro u t ⟨b, j, hb, hf, ht, _⟩
  exact ht ▸ h.2.2 u b hb j (by rw [hf]; simp [finJumps])

/-- **`g'` grew from `g`, in some rank**: `GrowU` with the measure
`Ranked` kept in place of `JumpsU` of the new blocks. -/
structure GrowR (g g' : Gen Map) : Prop where
  bo : g.bo ≤ g'.bo
  drop : g'.drop = g.drop
  keep : ∀ k b, k < g.bo → HoonMap.get g.blocks k = some b →
    ∃ b', HoonMap.get g'.blocks k = some b' ∧ b'.par = b.par ∧ b'.fin = b.fin
  new : ∀ k b', HoonMap.get g'.blocks k = some b' →
    (∃ b, HoonMap.get g.blocks k = some b ∧ b'.par = b.par ∧ b'.fin = b.fin) ∨
    (g.bo ≤ k ∧ k < g'.bo ∧ ∀ j ∈ finJumps b'.fin, j.there < g'.bo)
  rank : Ranked g → Ranked g'

theorem GrowR.refl (g : Gen Map) : GrowR g g :=
  ⟨Nat.le_refl _, rfl, fun _ b _ hb => ⟨b, hb, rfl, rfl⟩, fun _ b hb => Or.inl ⟨b, hb, rfl, rfl⟩, id⟩

theorem GrowR.trans {g0 g1 g2 : Gen Map} (a : GrowR g0 g1) (b : GrowR g1 g2) : GrowR g0 g2 where
  bo := Nat.le_trans a.bo b.bo
  drop := b.drop.trans a.drop
  keep := fun k x hk hx => by
    obtain ⟨x1, h1, p1, f1⟩ := a.keep k x hk hx
    obtain ⟨x2, h2, p2, f2⟩ := b.keep k x1 (Nat.lt_of_lt_of_le hk a.bo) h1
    exact ⟨x2, h2, p2.trans p1, f2.trans f1⟩
  new := fun k x hx => by
    rcases b.new k x hx with ⟨x1, h1, p1, f1⟩ | ⟨l, u, j⟩
    · rcases a.new k x1 h1 with ⟨x0, h0, p0, f0⟩ | ⟨l', u', j'⟩
      · exact Or.inl ⟨x0, h0, p1.trans p0, f1.trans f0⟩
      · exact Or.inr ⟨l', Nat.lt_of_lt_of_le u' b.bo, fun jj hj =>
          Nat.lt_of_lt_of_le (j' jj (f1 ▸ hj)) b.bo⟩
    · exact Or.inr ⟨Nat.le_trans a.bo l, u, j⟩
  rank := fun h => b.rank (a.rank h)

/-- Below the old `bo`, which blocks hop up does not change. -/
theorem GrowR.upAt_iff {g g' : Gen Map} (hg : GrowR g g') {x t : Nat} (hx : x < g.bo) :
    UpAt g'.blocks x t ↔ UpAt g.blocks x t := by
  constructor
  · rintro ⟨b, j, hb, hf, ht, hlt⟩
    rcases hg.new x b hb with ⟨b0, h0, _, f0⟩ | ⟨l, _, _⟩
    · exact ⟨b0, j, h0, f0.symm.trans hf, ht, hlt⟩
    · omega
  · rintro ⟨b, j, hb, hf, ht, hlt⟩
    obtain ⟨b', hb', _, f'⟩ := hg.keep x b hx hb
    exact ⟨b', j, hb', f'.trans hf, ht, hlt⟩

/-- **`GrowR` keeps `UpBelow`.** -/
theorem GrowR.up {g g' : Gen Map} (hg : GrowR g g') (hu : UpBelow g) : UpBelow g' := by
  rintro u t ⟨b, j, hb, hf, ht, hlt⟩
  rcases hg.new u b hb with ⟨b0, h0, _, f0⟩ | ⟨_, _, J⟩
  · exact Nat.lt_of_lt_of_le (hu u t ⟨b0, j, h0, f0.symm.trans hf, ht, hlt⟩) hg.bo
  · exact ht ▸ J j (by rw [hf]; simp [finJumps])

/-- A bound of a rank below a label. -/
theorem rank_bound (ρ : Nat → Nat) : ∀ n : Nat, ∃ M, ∀ j, j < n → ρ j < M
  | 0 => ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨M, hM⟩ := rank_bound ρ n
    refine ⟨max M (ρ n + 1), fun j hj => ?_⟩
    by_cases e : j < n
    · exact Nat.lt_of_lt_of_le (hM j e) (Nat.le_max_left _ _)
    · have : j = n := by omega
      subst this; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)

/-- **Every `GrowU` is a `GrowR`**: the old blocks keep their ranks, and
the new ones get the rank `upRk` above every old rank. -/
theorem GrowU.toR {g g' : Gen Map} (hg : GrowU g g') : GrowR g g' := by
  refine ⟨hg.bo, hg.drop, hg.keep, fun k b' hb => ?_, ?_⟩
  · rcases hg.new k b' hb with old | ⟨l, u, J⟩
    · exact Or.inl old
    · refine Or.inr ⟨l, u, fun j hj => ?_⟩
      rcases (J j hj).2 with ⟨a, _⟩ | ⟨_, _, c, _⟩
      · omega
      · exact c
  · rintro ⟨b1, ⟨ρ, hρ⟩, hJ⟩
    obtain ⟨M, hM⟩ := rank_bound ρ g.bo
    refine ⟨Nat.le_trans b1 hg.bo, ⟨fun k => if k < g.bo then ρ k else M + upRk g'.blocks k, ?_⟩, ?_⟩
    · intro k b' hk
      rcases hg.new k b' hk with ⟨b, hb, _, hf⟩ | ⟨l, u, J⟩
      · obtain ⟨k1, D⟩ := hρ k b hb
        refine ⟨k1, fun j hj => ?_⟩
        rw [hf] at hj
        have jl := hJ k b hb j hj
        refine ⟨(D j hj).1, ?_⟩
        simp only [jl, if_true]
        split
        · exact (D j hj).2
        · exact Nat.lt_of_lt_of_le (hM _ jl) (Nat.le_add_right _ _)
      · refine ⟨by omega, fun j hj => ?_⟩
        have R := upRk_lt_of_jumpsU hk J j hj
        refine ⟨R.1, ?_⟩
        simp only [show ¬ k < g.bo by omega, if_false]
        split
        · rename_i jl; exact Nat.lt_of_lt_of_le (hM _ jl) (Nat.le_add_right _ _)
        · exact Nat.add_lt_add_left R.2 _
    · intro k b' hk j hj
      rcases hg.new k b' hk with ⟨b, hb, _, hf⟩ | ⟨l, u, J⟩
      · exact Nat.lt_of_lt_of_le (hJ k b hb j (hf ▸ hj)) hg.bo
      · rcases (J j hj).2 with ⟨a, _⟩ | ⟨_, _, c, _⟩
        · omega
        · exact c

/-- **The ranked fact the final pass needs, from a run that starts at
`gen0`**: the blocks go down in some rank. -/
theorem GrowR.downRk_gen0 {g : Gen Map} (hg : GrowR gen0 g) : ∃ ρ : Nat → Nat, DownRk ρ g.blocks :=
  (hg.rank ranked_gen0).2.1

/-- **Blocks put between the ranks keep `Ranked`** (the frame of a step
that re-points old blocks, `+fork`): every new label has a `home`, an old
label `a` whose re-pointed block leads to it (`some a`: the label is of
`a`'s chain) or none (a block of the run proper), and a position `pos`.  An
old block keeps its terminator or jumps into its own chain; a chain block
jumps down in `pos` within its chain, or to a label that `a`'s OLD block
jumped to (the block that got the old body); a proper block jumps to old
labels, into chains, or down in `pos` to proper blocks.  The rank: the old
ranks scaled, each chain between its `a` and what `a` jumped to, the proper
blocks above all. -/
theorem ranked_insert {g g' : Gen Map} (hbo : g.bo ≤ g'.bo) (home : Nat → Option Nat) (pos : Nat → Nat)
    (hh : ∀ k a, home k = some a → a < g.bo)
    (hold : ∀ k b', k < g.bo → HoonMap.get g'.blocks k = some b' → ∃ b, HoonMap.get g.blocks k = some b ∧
      (b'.fin = b.fin ∨ ∀ j ∈ finJumps b'.fin, 1 ≤ j.there ∧ g.bo ≤ j.there ∧ j.there < g'.bo ∧
        home j.there = some k))
    (hnew : ∀ k b', g.bo ≤ k → HoonMap.get g'.blocks k = some b' → k < g'.bo ∧
      ∀ j ∈ finJumps b'.fin, 1 ≤ j.there ∧ j.there < g'.bo ∧
        (g.bo ≤ j.there → (home j.there = home k ∧ pos j.there < pos k) ∨
          (home k = Option.none ∧ (home j.there).isSome)) ∧
        (j.there < g.bo → ∀ a, home k = some a → ∃ b, HoonMap.get g.blocks a = some b ∧ j ∈ finJumps b.fin))
    (h : Ranked g) : Ranked g' := by
  obtain ⟨b1, ⟨ρ, hρ⟩, hJ⟩ := h
  obtain ⟨N, hN⟩ := rank_bound pos g'.bo
  obtain ⟨M, hM⟩ := rank_bound ρ g.bo
  obtain ⟨W, hW⟩ : ∃ W, W = N + 2 := ⟨_, rfl⟩
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : Nat → Nat, ∀ k, ρ' k = (if k < g.bo then W * (ρ k + 1) else
      match home k with
      | some a => W * ρ a + 1 + pos k
      | Option.none => W * (M + 1) + 1 + pos k) := ⟨_, fun _ => rfl⟩
  have old : ∀ k, k < g.bo → ρ' k = W * (ρ k + 1) := fun k hk => by rw [hρ', if_pos hk]
  have chain : ∀ k a, g.bo ≤ k → home k = some a → ρ' k = W * ρ a + 1 + pos k := fun k a hk ha => by
    rw [hρ', if_neg (by omega), ha]
  have prop : ∀ k, g.bo ≤ k → home k = Option.none → ρ' k = W * (M + 1) + 1 + pos k := fun k hk ha => by
    rw [hρ', if_neg (by omega), ha]
  have mul : ∀ x y, x < y → W * (x + 1) ≤ W * y := fun x y hxy => Nat.mul_le_mul_left W hxy
  have mulS : ∀ x, W * (x + 1) = W * x + N + 2 := fun x => by rw [Nat.mul_succ]; omega
  refine ⟨Nat.le_trans b1 hbo, ⟨ρ', fun k b' hk => ?_⟩, fun k b' hk j hj => ?_⟩
  · by_cases kl : k < g.bo
    · obtain ⟨b, hb, hf⟩ := hold k b' kl hk
      obtain ⟨k1, D⟩ := hρ k b hb
      refine ⟨k1, fun j hj => ?_⟩
      rcases hf with hf | hf
      · rw [hf] at hj
        have jl := hJ k b hb j hj
        refine ⟨(D j hj).1, ?_⟩
        have := mul _ _ (D j hj).2
        rw [old k kl, old _ jl, mulS (ρ k)]
        omega
      · obtain ⟨j1, jl, ju, jh⟩ := hf j hj
        refine ⟨j1, ?_⟩
        have := hN _ ju
        rw [old k kl, chain _ k jl jh, mulS (ρ k)]
        omega
    · have kl' : g.bo ≤ k := by omega
      obtain ⟨ku, hjs⟩ := hnew k b' kl' hk
      refine ⟨by omega, fun j hj => ?_⟩
      obtain ⟨j1, ju, hA, hB⟩ := hjs j hj
      refine ⟨j1, ?_⟩
      by_cases jl : j.there < g.bo
      · rw [old _ jl]
        cases hk' : home k with
        | some a =>
          obtain ⟨b, hb, hjb⟩ := hB jl a hk'
          have := mul _ _ ((hρ a b hb).2 j hjb).2
          rw [chain k a kl' hk']
          omega
        | none =>
          have := mul _ _ (hM _ jl)
          rw [prop k kl' hk', mulS M]
          omega
      · have jl' : g.bo ≤ j.there := by omega
        rcases hA jl' with ⟨e, pl⟩ | ⟨e, s⟩
        · cases hk' : home k with
          | some a =>
            rw [chain k a kl' hk', chain _ a jl' (e.trans hk')]
            omega
          | none =>
            rw [prop k kl' hk', prop _ jl' (e.trans hk')]
            omega
        · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp s
          have h1 := mul _ _ (hM _ (hh _ a ha))
          have h2 := hN _ ju
          rw [mulS (ρ a)] at h1
          rw [prop k kl' e, chain _ a jl' ha, mulS M]
          omega
  · by_cases kl : k < g.bo
    · obtain ⟨b, hb, hf⟩ := hold k b' kl hk
      rcases hf with hf | hf
      · exact Nat.lt_of_lt_of_le (hJ k b hb j (hf ▸ hj)) hbo
      · exact (hf j hj).2.2.1
    · exact ((hnew k b' (by omega) hk).2 j hj).2.1

end Comp
end SkaModel
end Formalization
