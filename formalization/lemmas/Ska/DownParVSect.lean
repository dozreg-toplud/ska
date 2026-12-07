import lemmas.Ska.DownParVSteps
import lemmas.Ska.CollapseRel

/-!
# `DPV` through `+sect`'s threading, through `cond` (track C2)

`+sect` (`sectThread`) moves no jump: it adds parameters to the join (fresh: `+re` in `sectStep`)
and prepends arguments to the hops of the two branch ends into it: `~` or the definition `df` of a
proxy that a branch made (`cond.gen` after the branch minus before) and that is read outside the
branch's region.  So `DPV` is kept when each such `df` is below `re` and is no parameter or virtual
parameter of a label below the join (`SectCondOK`, read off `cond`).

* **`downParV_rethread`**: a step that keeps every block's label and jump targets, only adds
  parameters at least `R` and arguments in a set `D` of registers safe below the targets they are
  passed to, keeps `DPV` (and every argument below `R`) when every old argument is below `R`.
* `sp_foldlM`: the folds of `sectStep` (the accumulator of `+sect`).
* **`downParV_sectThread`**: `DPV` through `sectThread` from `SectCondOK`.
* **`downParV_sect`** (track C3): `+sect` whole keeps `DPV` from `SectCondOK` at the state it starts
  from: the two blocks where the branches begin pass nothing (`+sect` crashes otherwise), `set-tag`
  is quiet, and the new blocks are at fresh labels the join's target does not reach.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map]

/-- Every argument of every jump is below `R`. -/
def ArgLt (bl : Map Blob) (R : Nat) : Prop :=
  ∀ y b j r, HoonMap.get bl y = some b → j ∈ getJmps b.fin → some r ∈ j.args → r < R

/-- Paths of blocks whose jumps keep their targets are old paths. -/
theorem rfrom_of_there {bl bl' : Map Blob}
    (hf : ∀ y b', HoonMap.get bl' y = some b' → ∃ b, HoonMap.get bl y = some b ∧
      ∀ j' ∈ getJmps b'.fin, ∃ j ∈ getJmps b.fin, j.there = j'.there) :
    ∀ x z, RFrom bl' x z → RFrom bl x z := by
  intro x z h
  induction h with
  | refl => exact RFrom.refl _
  | step hb hj _ ih =>
    obtain ⟨b, hb0, hj0⟩ := hf _ _ hb
    obtain ⟨j, hj1, e⟩ := hj0 _ hj
    exact RFrom.step hb0 hj1 (e ▸ ih)

/-- **A step that moves no jump keeps `DPV`** when its new parameters are at least `R`, above every
old argument, and its new arguments are in `D`, each safe below the target it is passed to; every
argument after is below `R` (track C9i). -/
theorem downParV_rethread {bl bl' : Map Blob} {V : Nat → List Nat} {R : Nat} {D : Nat → Nat → Prop}
    (hd : DownParV bl V) (ha : ArgLt bl R)
    (hpar : ∀ z bz', HoonMap.get bl' z = some bz' → ∃ bz, HoonMap.get bl z = some bz ∧ ∀ p ∈ bz'.par, p ∈ bz.par ∨ R ≤ p)
    (hj : ∀ y b' j', HoonMap.get bl' y = some b' → j' ∈ getJmps b'.fin → ∃ b j, HoonMap.get bl y = some b ∧
      j ∈ getJmps b.fin ∧ j.there = j'.there ∧ ∀ r, some r ∈ j'.args → some r ∈ j.args ∨ D j'.there r)
    (hD : ∀ t r, D t r → r < R ∧ ∀ z, RFrom bl t z → r ∉ V z ∧ ∀ bz, HoonMap.get bl z = some bz → r ∉ bz.par) :
    DownParV bl' V ∧ ArgLt bl' R := by
  refine ⟨?_, fun y b' j' r hb' hj' hr' => ?_⟩
  rotate_left
  · obtain ⟨b, j, hb, hjj, -, harg⟩ := hj y b' j' hb' hj'
    rcases harg r hr' with h1 | h1
    · exact ha y b j r hb hjj h1
    · exact (hD _ r h1).1
  have hr := rfrom_of_there (bl := bl) (bl' := bl') fun y b' hb' => by
    obtain ⟨b, hb, -⟩ := hpar y b' hb'
    refine ⟨b, hb, fun j' hj' => ?_⟩
    obtain ⟨b1, j, hb1, hj1, e, -⟩ := hj y b' j' hb' hj'
    rw [hb] at hb1; cases hb1
    exact ⟨j, hj1, e⟩
  intro y b' j' hb' hj' r hr' z hz
  obtain ⟨b, j, hb, hjj, e, harg⟩ := hj y b' j' hb' hj'
  have hz0 : RFrom bl j.there z := e ▸ hr _ _ hz
  -- the old facts of `r` below the target
  have old : r < R ∧ r ∉ V z ∧ ∀ bz, HoonMap.get bl z = some bz → r ∉ bz.par := by
    rcases harg r hr' with h1 | h1
    · exact ⟨ha y b j r hb hjj h1, hd y b j hb hjj r h1 z hz0⟩
    · obtain ⟨l, s⟩ := hD _ r h1
      exact ⟨l, s z (hr _ _ hz)⟩
  refine ⟨old.2.1, fun bz' hbz' hm => ?_⟩
  obtain ⟨bz, hbz, hp⟩ := hpar z bz' hbz'
  rcases hp r hm with h1 | h1
  · exact old.2.2 bz hbz h1
  · exact absurd old.1 (Nat.not_lt.mpr h1)

/-! ## The folds of `sectStep` -/

/-- The accumulator of `+sect` from the parameters `par0` and the arguments `a0`, `a1`, against
the blocks `B` and the bound `R`: blocks kept, `re` at least `R`, each new parameter at least `R`,
each new argument `~` or a register of `D`. -/
def SP (B : Map Blob) (R : Nat) (par0 : List Nat) (a0 a1 : List (Option Nat)) (D : Nat → Prop)
    (acc : SectAcc Map) (g : Comp.Gen Map) : Prop :=
  g.blocks = B ∧ R ≤ g.re ∧ (∀ p ∈ acc.2.2.2, p ∈ par0 ∨ R ≤ p) ∧
    (∀ a ∈ acc.2.1, a ∈ a0 ∨ a = Option.none ∨ ∃ df, a = some df ∧ D df) ∧
    (∀ a ∈ acc.2.2.1, a ∈ a1 ∨ a = Option.none ∨ ∃ df, a = some df ∧ D df)

theorem sp_sectStep {B : Map Blob} {R : Nat} {par0 : List Nat} {a0 a1 : List (Option Nat)} {D : Nat → Prop}
    {rid : Nat} {yes : Bool} {made : Map (Nat × List Nat)}
    (hm : ∀ k df tag, HoonMap.get made k = some (df, tag) → tag.any (· == rid) = false → D df)
    {acc acc' : SectAcc Map} {k : Nat} {g g' : Comp.Gen Map} (hs : SP B R par0 a0 a1 D acc g)
    (h : sectStep rid yes made acc k g = some (acc', g')) : SP B R par0 a0 a1 D acc' g' := by
  obtain ⟨hb, hre, hp, h0, h1⟩ := hs
  unfold sectStep at h
  split at h
  · cases h; exact ⟨hb, hre, hp, h0, h1⟩
  · rename_i df tag hk
    split at h
    · cases h; exact ⟨hb, hre, hp, h0, h1⟩
    · rename_i hn
      have hD : D df := hm k df tag hk (by simpa only [Bool.not_eq_true] using hn)
      split at h
      · cases h; exact ⟨hb, hre, hp, h0, h1⟩
      · cases h
        cases yes
        · refine ⟨hb, by simp only; omega, ?_, ?_, ?_⟩
          · intro p hp'
            simp only [Bool.false_eq_true, if_false, List.mem_cons] at hp'
            rcases hp' with rfl | hp'
            · exact Or.inr hre
            · exact hp p hp'
          · intro a ha
            simp only [Bool.false_eq_true, if_false, List.mem_cons] at ha
            rcases ha with rfl | ha
            · exact Or.inr (Or.inl rfl)
            · exact h0 a ha
          · intro a ha
            simp only [Bool.false_eq_true, if_false, List.mem_cons] at ha
            rcases ha with rfl | ha
            · exact Or.inr (Or.inr ⟨df, rfl, hD⟩)
            · exact h1 a ha
        · refine ⟨hb, by simp only; omega, ?_, ?_, ?_⟩
          · intro p hp'
            simp only [if_true, List.mem_cons] at hp'
            rcases hp' with rfl | hp'
            · exact Or.inr hre
            · exact hp p hp'
          · intro a ha
            simp only [if_true, List.mem_cons] at ha
            rcases ha with rfl | ha
            · exact Or.inr (Or.inr ⟨df, rfl, hD⟩)
            · exact h0 a ha
          · intro a ha
            simp only [if_true, List.mem_cons] at ha
            rcases ha with rfl | ha
            · exact Or.inr (Or.inl rfl)
            · exact h1 a ha

theorem sp_foldlM {B : Map Blob} {R : Nat} {par0 : List Nat} {a0 a1 : List (Option Nat)} {D : Nat → Prop}
    {rid : Nat} {yes : Bool} {made : Map (Nat × List Nat)}
    (hm : ∀ k df tag, HoonMap.get made k = some (df, tag) → tag.any (· == rid) = false → D df) :
    ∀ (ks : List Nat) (acc acc' : SectAcc Map) (g g' : Comp.Gen Map), SP B R par0 a0 a1 D acc g →
    (ks.foldlM (sectStep rid yes made) acc : CM Map (SectAcc Map)) g = some (acc', g') → SP B R par0 a0 a1 D acc' g'
  | [], acc, acc', g, g', hs, h => by
    simp only [List.foldlM] at h
    cases st_pure h
    exact hs
  | k :: ks, acc, acc', g, g', hs, h => by
    simp only [List.foldlM] at h
    obtain ⟨a1', g1, h1, h2⟩ := st_bind h
    exact sp_foldlM hm ks _ _ _ _ (sp_sectStep hm hs h1) h2

/-- **The cond fact of `+sect`**: each proxy a branch made (the yes branch: `cond` minus `cw`, the no
branch: `cw` minus `cb`) and reads outside the branch's region `rid` has its definition below `re`,
and that definition is no parameter or virtual parameter of a label below the join `t`. -/
def SectCondOK [HoonMapKeys Map] (g : Comp.Gen Map) (V : Nat → List Nat) (rid t : Nat)
    (cb cw : Map (Nat × List Nat)) : Prop :=
  ∀ k df tag, (HoonMap.get (difM g.cond cw) k = some (df, tag) ∨ HoonMap.get (difM cw cb) k = some (df, tag)) →
    tag.any (· == rid) = false →
    df < g.re ∧ ∀ z, RFrom g.blocks t z → df ∉ V z ∧ ∀ bz, HoonMap.get g.blocks z = some bz → df ∉ bz.par

theorem jabBlock_some {o : Nat} {f : Blob → Option Blob} {g g' : Comp.Gen Map} {u : Unit}
    (h : jabBlock o f g = some (u, g')) :
    ∃ b b', HoonMap.get g.blocks o = some b ∧ f b = some b' ∧ g' = { g with blocks := HoonMap.put g.blocks o b' } := by
  unfold jabBlock at h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b', hb', h⟩ := Option.map_eq_some_iff.mp h
  cases h
  exact ⟨b, b', hb, hb', rfl⟩

/-- **`+sect`'s threading keeps `DPV`**, from the cond fact at the join (`SectCondOK`), every
argument below `re`, and the join and the two branch ends distinct.  Track C9i: and every argument
below the old `re`, `re` grows, every block keeps its jump targets, and every label
but the join keeps its parameters (or its lack of a block). -/
theorem downParV_sectThread [HoonMapKeys Map] {g g' : Comp.Gen Map} {V : Nat → List Nat} {rid o0end o1end : Nat}
    {cb cw : Map (Nat × List Nat)} {u : Unit} (hd : DownParV g.blocks V) (ha : ArgLt g.blocks g.re)
    (hc : ∀ b0 t0, HoonMap.get g.blocks o0end = some b0 → b0.fin = Termin.hop t0 →
      SectCondOK g V rid t0.there cb cw ∧ o0end ≠ t0.there ∧ o1end ≠ t0.there ∧ o0end ≠ o1end)
    (h : sectThread rid o0end o1end cb cw g = some (u, g')) :
    DownParV g'.blocks V ∧ ArgLt g'.blocks g.re ∧ g.re ≤ g'.re ∧
      (∀ x b, HoonMap.get g.blocks x = some b → ∃ b', HoonMap.get g'.blocks x = some b' ∧
        ∀ j ∈ getJmps b.fin, ∃ j' ∈ getJmps b'.fin, j'.there = j.there) ∧
      ∀ b0 t0, HoonMap.get g.blocks o0end = some b0 → b0.fin = Termin.hop t0 → ∀ k, k ≠ t0.there →
        (HoonMap.get g'.blocks k).map Blob.par = (HoonMap.get g.blocks k).map Blob.par := by
  unfold sectThread at h
  obtain ⟨b0, hb0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b1, hb1, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  rotate_left
  · cases h
  rename_i t0 t1 hf0 hf1
  split at h
  · cases h
  rename_i hne
  have htt : t1.there = t0.there := (Classical.not_not.mp hne).symm
  obtain ⟨hco, n0, n1, n01⟩ := hc b0 t0 hb0 hf0
  obtain ⟨bt, hbt, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨acc1, gf1, hf1', h⟩ := st_bind h
  obtain ⟨acc2, gf2, hf2', h⟩ := st_bind h
  obtain ⟨u4, gh1, hj1, h⟩ := st_bind h
  obtain ⟨u5, gh2, hj2, hj3⟩ := st_bind h
  let D : Nat → Prop := fun df => ∃ k tag, (HoonMap.get (difM g.cond cw) k = some (df, tag) ∨
    HoonMap.get (difM cw cb) k = some (df, tag)) ∧ tag.any (· == rid) = false
  have s0 : SP g.blocks g.re bt.par t0.args t1.args D
      ((HoonMap.empty, t0.args, t1.args, bt.par) : SectAcc Map) g :=
    ⟨rfl, Nat.le_refl _, fun p hp => Or.inl hp, fun a ha => Or.inl ha, fun a ha => Or.inl ha⟩
  have s1 := sp_foldlM (D := D) (fun k df tag hk ht => ⟨k, tag, Or.inl hk, ht⟩) _ _ _ _ _ s0 hf1'
  obtain ⟨e2, hre2, hp2, ha0, ha1⟩ := sp_foldlM (D := D) (fun k df tag hk ht => ⟨k, tag, Or.inr hk, ht⟩) _ _ _ _ _ s1 hf2'
  obtain ⟨c, c', hc0, hc', rfl⟩ := jabBlock_some hj1
  rw [e2, hbt] at hc0; cases hc0; cases hc'
  obtain ⟨d, d', hd0, hd', rfl⟩ := jabBlock_some hj2
  rw [HoonMap.get_put, if_neg n0, e2, hb0] at hd0; cases hd0
  simp only [lensHop, hf0] at hd'; cases hd'
  obtain ⟨f, f', hf, hf', rfl⟩ := jabBlock_some hj3
  rw [HoonMap.get_put, HoonMap.get_put, if_neg (Ne.symm n01), if_neg n1, e2, hb1] at hf; cases hf
  simp only [lensHop, hf1] at hf'; cases hf'
  dsimp only
  rw [e2]
  refine (fun (H : _ ∧ _) => ⟨H.1, H.2, hre2, ?rp, fun b0' t0' hb0' hf0' k hk => ?par⟩)
    (downParV_rethread (R := g.re) (D := fun t r => t = t0.there ∧ D r) hd ha (fun z bz' hz => ?_)
    (fun y b' j' hy hj' => ?_) (fun t r ⟨et, k, tag, hk, ht⟩ => ?_))
  case rp =>
    intro x b hb
    rw [HoonMap.get_put, HoonMap.get_put, HoonMap.get_put]
    split
    · rename_i e; subst e; rw [hb1] at hb; cases hb
      refine ⟨_, rfl, fun j hj => ?_⟩
      rw [hf1] at hj; simp only [getJmps, List.mem_singleton] at hj; subst hj
      exact ⟨_, List.mem_singleton_self _, rfl⟩
    split
    · rename_i _ e; subst e; rw [hb0] at hb; cases hb
      refine ⟨_, rfl, fun j hj => ?_⟩
      rw [hf0] at hj; simp only [getJmps, List.mem_singleton] at hj; subst hj
      exact ⟨_, List.mem_singleton_self _, rfl⟩
    split
    · rename_i _ _ e; subst e; rw [hbt] at hb; cases hb
      exact ⟨_, rfl, fun j hj => ⟨j, hj, rfl⟩⟩
    · exact ⟨b, hb, fun j hj => ⟨j, hj, rfl⟩⟩
  case par =>
    rw [hb0] at hb0'; cases hb0'; rw [hf0] at hf0'; cases hf0'
    rw [HoonMap.get_put, HoonMap.get_put, HoonMap.get_put]
    split
    · rename_i e; subst e; rw [hb1]; rfl
    split
    · rename_i _ e; subst e; rw [hb0]; rfl
    first | rfl | rw [if_neg hk]
  · rw [HoonMap.get_put, HoonMap.get_put, HoonMap.get_put] at hz
    split at hz
    · cases hz; exact ⟨b1, by rename_i e; rw [e]; exact hb1, fun p hp => Or.inl hp⟩
    split at hz
    · cases hz; exact ⟨b0, by rename_i _ e; rw [e]; exact hb0, fun p hp => Or.inl hp⟩
    split at hz
    · cases hz; exact ⟨bt, by rename_i _ _ e; rw [e]; exact hbt, hp2⟩
    · exact ⟨bz', hz, fun p hp => Or.inl hp⟩
  · rw [HoonMap.get_put, HoonMap.get_put, HoonMap.get_put] at hy
    split at hy
    · cases hy
      rename_i e; subst e
      simp only [getJmps, List.mem_singleton] at hj'; subst hj'
      refine ⟨b1, t1, hb1, by simp [hf1, getJmps], rfl, fun r hr => ?_⟩
      rcases ha1 _ hr with h1 | h1 | ⟨df, e, hD⟩
      · exact Or.inl h1
      · cases h1
      · cases e; exact Or.inr ⟨htt, hD⟩
    split at hy
    · cases hy
      rename_i _ e; subst e
      simp only [getJmps, List.mem_singleton] at hj'; subst hj'
      refine ⟨b0, t0, hb0, by simp [hf0, getJmps], rfl, fun r hr => ?_⟩
      rcases ha0 _ hr with h1 | h1 | ⟨df, e, hD⟩
      · exact Or.inl h1
      · cases h1
      · cases e; exact Or.inr ⟨rfl, hD⟩
    split at hy
    · cases hy
      rename_i _ _ e; subst e
      exact ⟨bt, j', hbt, hj', rfl, fun r hr => Or.inl hr⟩
    · exact ⟨b', j', hy, hj', rfl, fun r hr => Or.inl hr⟩
  · subst et
    exact hco k r tag hk ht

/-! ## `+sect` whole -/

variable {S : Type} [HoonSet S]

/-- The checks that end `+sect`: they pass only when both branch results' jumps pass nothing, and then
return the value (track C9i). -/
theorem ifs_some {α : Type} {a b : List (Option Nat)} {v : α} {s : Comp.Gen Map} {r : α × Comp.Gen Map}
    (h : ((if a ≠ [] then fun _ => Option.none else if b ≠ [] then fun _ => Option.none else pure v : CM Map α) s = some r)) :
    a = [] ∧ b = [] ∧ r.2 = s ∧ r.1 = v := by
  by_cases ha : a = []
  · by_cases hb : b = []
    · rw [if_neg (by simpa using ha), if_neg (by simpa using hb)] at h
      cases st_pure h; exact ⟨ha, hb, rfl, rfl⟩
    · rw [if_neg (by simpa using ha), if_pos hb] at h; cases h
  · rw [if_pos ha] at h; cases h

/-- **`+sect` keeps `DPV`**: the two blocks where the branches begin hop to the branches' starts
passing nothing (`+sect` crashes otherwise), `set-tag` is quiet, and the threading keeps `DPV` from
the cond fact (`SectCondOK`) at the state `+sect` starts from. -/
theorem downParV_sect [HoonMapKeys Map] {nex0 nex1 : NextL S} {o0end o1end : Nat} {rb : List Nat}
    {cb cw : Map (Nat × List Nat)} {g g' : Comp.Gen Map} {x : Lazy S × Nat × Nat} {V : Nat → List Nat}
    (hd : DownParV g.blocks V) (hl : LabLt g) (hj : JmpLt g) (ha : ArgLt g.blocks g.re)
    (ho0 : o0end < g.bo) (ho1 : o1end < g.bo)
    (hc : ∀ rid b0 t0, rb.head? = some rid → HoonMap.get g.blocks o0end = some b0 → b0.fin = Termin.hop t0 →
      SectCondOK g V rid t0.there cb cw ∧ o0end ≠ t0.there ∧ o1end ≠ t0.there ∧ o0end ≠ o1end)
    (h : sect nex0 nex1 o0end o1end rb cb cw g = some (x, g')) : DownParV g'.blocks V := by
  cases rb with
  | nil => cases h
  | cons rid rest =>
  unfold sect at h
  obtain ⟨o0b, g1, h1, h⟩ := st_bind h
  rw [emit_apply] at h1; cases h1
  obtain ⟨o1b, g2, h2, h⟩ := st_bind h
  rw [emit_apply] at h2; cases h2
  obtain ⟨u1, g3, h3, h⟩ := st_bind h
  rw [setTag_apply] at h3; cases h3
  obtain ⟨u2, g4, h4, h⟩ := st_bind h
  rw [setTag_apply] at h4; cases h4
  obtain ⟨g5, G, h5, h⟩ := st_bind h
  injection h5 with h5
  injection h5 with _h5a hG
  rw [show g5 = G from _h5a.symm.trans hG] at h
  simp only at h
  have hGd : G.drop = g.drop := by simp [← hG, Gen.emitted]
  have Gre : G.re = g.re := by simp [← hG, Gen.emitted]
  have Gcond : G.cond = g.cond := by simp only [← hG, tagged_cond, Gen.emitted]
  -- the checks after the threading
  have e01 : nex0.th.args = [] ∧ nex1.th.args = [] := by
    split at h
    · exact ⟨(ifs_some h).1, (ifs_some h).2.1⟩
    · obtain ⟨u3, g6, -, h⟩ := st_bind h
      exact ⟨(ifs_some h).1, (ifs_some h).2.1⟩
  obtain ⟨e0, e1⟩ := e01
  cases hdr : g.drop with
  | true =>
    rw [hGd, hdr, if_pos rfl] at h
    have e2 := (ifs_some h).2.2.1; simp only at e2; rw [e2]
    have : G.blocks = g.blocks := by simp [← hG, Gen.emitted, hdr]
    rw [this]; exact hd
  | false =>
  rw [hGd, hdr] at h
  simp only [Bool.false_eq_true, if_false] at h
  obtain ⟨u3, g6, h6, h⟩ := st_bind h
  have e2 := (ifs_some h).2.2.1; simp only at e2; rw [e2]
  have GB : G.blocks = HoonMap.put (HoonMap.put g.blocks g.bo ⟨[], [], Termin.hop nex0.th⟩) (g.bo + 1)
      ⟨[], [], Termin.hop nex1.th⟩ := by simp [← hG, Gen.emitted, hdr]
  have Gget : ∀ k, k < g.bo → HoonMap.get G.blocks k = HoonMap.get g.blocks k := fun k hk => by
    rw [GB, HoonMap.get_put, HoonMap.get_put, if_neg (by omega), if_neg (by omega)]
  have Gnew : ∀ k b, HoonMap.get G.blocks k = some b → g.bo ≤ k → ∀ j ∈ getJmps b.fin, j.args = [] := by
    intro k b hk hk' j hj
    rw [GB, HoonMap.get_put, HoonMap.get_put] at hk
    split at hk
    · cases hk; simp [getJmps] at hj; subst hj; exact e1
    split at hk
    · cases hk; simp [getJmps] at hj; subst hj; exact e0
    · have := hl k b hk; omega
  have GlabLt : ∀ k b, HoonMap.get g.blocks k = some b → k < g.bo := hl
  have dG : DownParV G.blocks V :=
    downParV_fresh hd GlabLt (fun k b j hb hj' => hj k b j hb hj') Gget
      fun y b' j hb' hy hj' => safeV_nil fun r hr => by rw [Gnew y b' hb' hy j hj'] at hr; cases hr
  have sG : ∀ x, x < g.bo → SameAt x g.blocks G.blocks := fun x hx => sameAt_of_get (Gget x hx)
  have hnG : ∀ y b j, HoonMap.get g.blocks y = some b → j ∈ getJmps b.fin → SameAt j.there g.blocks G.blocks :=
    fun y b j hb hj' => sG _ (hj y b j hb hj')
  -- the threading
  · refine (downParV_sectThread dG ?_ (fun b0 t0 hb0 hf0 => ?_) h6).1
    · intro y b j r hb hj' hr
      by_cases hy : y < g.bo
      · rw [Gget y hy] at hb; rw [Gre]; exact ha y b j r hb hj' hr
      · rw [Gnew y b hb (Nat.le_of_not_lt hy) j hj'] at hr; cases hr
    · rw [Gget _ ho0] at hb0
      have ht : t0.there < g.bo := hj _ _ t0 hb0 (by simp [getJmps, hf0])
      obtain ⟨hco, n0, n1, n01⟩ := hc rid b0 t0 rfl hb0 hf0
      refine ⟨fun k df tag hk ht' => ?_, n0, n1, n01⟩
      rw [Gcond] at hk
      obtain ⟨l, s⟩ := hco k df tag hk ht'
      refine ⟨Gre ▸ l, fun z hz => ?_⟩
      obtain ⟨hz0, hsz⟩ := rfrom_sameAt hnG _ _ hz (sG _ ht)
      obtain ⟨s1, s2⟩ := s z hz0
      refine ⟨s1, fun bz hbz => ?_⟩
      cases hbz0 : HoonMap.get g.blocks z with
      | none => rw [hsz.2 hbz0] at hbz; cases hbz
      | some bz0 =>
        obtain ⟨bz1, hbz1, hp1, -⟩ := hsz.1 bz0 hbz0
        rw [hbz] at hbz1; cases hbz1
        rw [hp1]; exact s2 bz0 hbz0

#check @downParV_rethread
#check @sp_foldlM
#check @downParV_sectThread
#check @ifs_some
#check @downParV_sect

end Raw
end SkaModel
end Formalization
