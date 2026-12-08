import lemmas.Ska.CondFamWalk
import lemmas.Ska.RunTotalReach
import lemmas.Ska.RawStFork
import lemmas.Ska.RawInvCLKUStepsS

/-!
# `+fork` keeps the cond family (track CF1, 2026-12-09): the field `fork` of `CondStepOpen`

`+fork` (model `forkL`, `Ska/CompLazyRun.lean`) forks the lazy need of one `next` into two on the test register `rc`.
Per node of the tree `+fork-need` makes a JOIN block whose parameters are the node's registers and which hops to the
node's label; per entry `ob` of the tree `+insert-hop` turns the lazy block `ob` into an empty hop to a fresh `%brz`
block on a fresh proxy `p` of `rc` (a new entry `p -> [rc tag(ob)]` of `cond`), and moves its body and end to a fresh
label `oi2`, which the kids' joins hop to.

* `FkI bl0 F ρ bl bo`: the loop's invariant against the blocks `bl0` of its start, with a ghost map `ρ` from every
  label to the old label that OWNS it (the identity below the start's `bo`, the entry `ob` on the five labels made
  for it, the goal's target on the three labels of the root): every jump `u -> t` of the blocks is a path
  `ρ u ->* ρ t` of `bl0` (`edge`), and every definition of `bl0` at `(o, i)` is a definition at `(o', i)` with
  `ρ o' = o` (`site`: the body of `ob` at `oi2`).  So a path of the end from an old label to a label owned by `o`
  is a path of the start to `o` (`FkI.lift`): the PATH LEMMA.
* `FkT`: what a step keeps (the blocks at fresh labels, `ρ` below the old `bo`, `cond` but for entries `(rc, _)`).
* `TP F ρ bl z r`: `r` is a parameter of a block at a fresh label owned by `z` (the join of the node at `z`).
* `forkLoop_fkI` / `forkForks_fkI` / `forkBonds_fkI`: the mutual induction over the lazy tree; `forkL_fkI`: `+fork`
  itself.
* `gxd_fresh`, `condFam_fork_gxd`: the three hypotheses on `rc` below that are potential facts, from the potential
  of the state before `re` at a measure that counts the definitions.
* **`condFam_fork`**: the field `CondStepOpen.fork` (`Ska/CondFamRun.lean`) with four more hypotheses on the test
  register `rc` (the fresh register of `re`): `g0.re ≤ rc` (the run's `re` is past its start's; `CondFam` has the
  clause for `bo` only), and at the state before `re`: `rc` is defined in no block, is a register of no tree of the
  stack and of no req need (the potential at `re ≤ rc`).  The definition `rc` of the new proxies has the ORPHAN
  reason of `CondWhy` (the family reads no ghost mark since track CU4); the field's `GXl` is not read.
  An old entry keeps its reason: a definition at an entry's block is one at `oi2`, which no entry of the goal tree
  reaches (it is owned by `ob`); a register of the forked tree at `z` is a parameter of the join owned by `z`; an
  orphan stays one (`Orph.keepG` at `kur_forkL`'s count over the definitions).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] [MapKeys Map]

/-! ## The invariant of `+fork`'s loop -/

/-- A definition is at a label that has a block. -/
theorem defSite_blk {bl : Map Blob} {r o : Nat} :
    ∀ {i : Option Nat}, DefSite bl r (o, i) → ∃ b, HoonMap.get bl o = some b
  | Option.none, ⟨b, hb, _⟩ => ⟨b, hb⟩
  | some _, ⟨b, _, hb, _⟩ => ⟨b, hb⟩

/-- **The invariant of `+fork`'s loop** against the blocks `bl0` of its start (labels below `F`), with the ghost
owner map `ρ`: the identity below `F`; every block and every jump's target below `bo`; every jump is a path of `bl0`
between the owners (`edge`); every definition of `bl0` is one at a label its label owns, at the same place of the
block, at a fresh label or the old one (`site`). -/
structure FkI (bl0 : Map Blob) (F : Nat) (ρ : Nat → Nat) (bl : Map Blob) (bo : Nat) : Prop where
  id : ∀ u, u < F → ρ u = u
  lab : ∀ u b, HoonMap.get bl u = some b → u < bo
  tg : ∀ u b j, HoonMap.get bl u = some b → j ∈ getJmps b.fin → j.there < bo
  edge : ∀ u b j, HoonMap.get bl u = some b → j ∈ getJmps b.fin → RFrom bl0 (ρ u) (ρ j.there)
  site : ∀ df o i, DefSite bl0 df (o, i) → ∃ o', DefSite bl df (o', i) ∧ ρ o' = o ∧ (F ≤ o' ∨ o' = o)

/-- **What a step of the loop keeps**: `bo` grows, the owners below the old `bo`, the blocks at fresh labels, and
`cond` but for new entries whose definition is `rc`. -/
structure FkT (F rc : Nat) (ρ : Nat → Nat) (g : Comp.Gen Map) (ρ' : Nat → Nat) (g' : Comp.Gen Map) : Prop where
  bo : g.bo ≤ g'.bo
  agree : ∀ u, u < g.bo → ρ' u = ρ u
  keep : ∀ u b, F ≤ u → HoonMap.get g.blocks u = some b → HoonMap.get g'.blocks u = some b
  cond : ∀ k v, HoonMap.get g'.cond k = some v → HoonMap.get g.cond k = some v ∨ v.1 = rc

/-- **`r` is a parameter of a block at a fresh label that `z` owns** (the join `+fork-need` makes for the node at
`z`). -/
def TP (F : Nat) (ρ : Nat → Nat) (bl : Map Blob) (z r : Nat) : Prop :=
  ∃ o', F ≤ o' ∧ (∃ b, HoonMap.get bl o' = some b ∧ r ∈ b.par) ∧ ρ o' = z

section Inv
variable {bl0 : Map Blob} {F rc : Nat}

theorem FkI.none {ρ : Nat → Nat} {bl : Map Blob} {bo : Nat} (h : FkI bl0 F ρ bl bo) {u : Nat} (hu : bo ≤ u) :
    HoonMap.get bl u = Option.none := by
  cases e : HoonMap.get bl u with
  | none => rfl
  | some b => exact absurd (h.lab u b e) (Nat.not_lt.mpr hu)

/-- **The path lemma**: a path of the blocks is a path of the start's blocks between the owners. -/
theorem FkI.lift {ρ : Nat → Nat} {bl : Map Blob} {bo : Nat} (h : FkI bl0 F ρ bl bo) {x z : Nat}
    (p : RFrom bl x z) : RFrom bl0 (ρ x) (ρ z) := by
  induction p with
  | refl => exact RFrom.refl _
  | step hb hj _ ih => exact (h.edge _ _ _ hb hj).trans ih

/-- The invariant at more labels, the owners kept below the old `bo`. -/
theorem FkI.same {ρ ρ' : Nat → Nat} {bl : Map Blob} {bo bo' : Nat} (h : FkI bl0 F ρ bl bo) (hF : F ≤ bo)
    (hbo : bo ≤ bo') (ha : ∀ u, u < bo → ρ' u = ρ u) : FkI bl0 F ρ' bl bo' where
  id u hu := (ha u (Nat.lt_of_lt_of_le hu hF)).trans (h.id u hu)
  lab u b e := Nat.lt_of_lt_of_le (h.lab u b e) hbo
  tg u b j e hj := Nat.lt_of_lt_of_le (h.tg u b j e hj) hbo
  edge u b j e hj := by rw [ha u (h.lab u b e), ha _ (h.tg u b j e hj)]; exact h.edge u b j e hj
  site df o i hs := by
    obtain ⟨o', h1, h2, h3⟩ := h.site df o i hs
    obtain ⟨b, e⟩ := defSite_blk h1
    exact ⟨o', h1, (ha o' (h.lab o' b e)).trans h2, h3⟩

/-- The invariant after a block is put at a label that had none, each of its jumps a path between the owners. -/
theorem FkI.put {ρ ρ' : Nat → Nat} {bl : Map Blob} {bo bo' k : Nat} {b : Blob} (h : FkI bl0 F ρ bl bo) (hF : F ≤ bo)
    (hbo : bo ≤ bo') (hk : k < bo') (hn : HoonMap.get bl k = Option.none) (ha : ∀ u, u < bo → ρ' u = ρ u)
    (hj : ∀ j ∈ getJmps b.fin, j.there < bo' ∧ RFrom bl0 (ρ' k) (ρ' j.there)) :
    FkI bl0 F ρ' (HoonMap.put bl k b) bo' where
  id u hu := (ha u (Nat.lt_of_lt_of_le hu hF)).trans (h.id u hu)
  lab u b' e := by
    rw [HoonMap.get_put] at e
    by_cases hu : u = k
    · rw [hu]; exact hk
    · rw [if_neg hu] at e; exact Nat.lt_of_lt_of_le (h.lab u b' e) hbo
  tg u b' j e hj' := by
    rw [HoonMap.get_put] at e
    by_cases hu : u = k
    · rw [if_pos hu] at e; cases e; exact (hj j hj').1
    · rw [if_neg hu] at e; exact Nat.lt_of_lt_of_le (h.tg u b' j e hj') hbo
  edge u b' j e hj' := by
    rw [HoonMap.get_put] at e
    by_cases hu : u = k
    · rw [if_pos hu] at e; cases e; rw [hu]; exact (hj j hj').2
    · rw [if_neg hu] at e
      rw [ha u (h.lab u b' e), ha _ (h.tg u b' j e hj')]; exact h.edge u b' j e hj'
  site df o i hs := by
    obtain ⟨o', h1, h2, h3⟩ := h.site df o i hs
    obtain ⟨b1, e1⟩ := defSite_blk h1
    have hne : o' ≠ k := fun hh => by rw [hh, hn] at e1; cases e1
    exact ⟨o', defSite_of_get (by rw [HoonMap.get_put, if_neg hne]) h1, (ha o' (h.lab o' b1 e1)).trans h2, h3⟩

/-- **The invariant after `+insert-hop`**: the block at `a` becomes an empty hop to `o1`, its body and end move to
`o2`; both labels are owned by `a`'s owner; a definition in the body of `a` is now one at `o2`. -/
theorem FkI.ins {ρ : Nat → Nat} {bl : Map Blob} {bo a o1 o2 : Nat} {b : Blob} (h : FkI bl0 F ρ bl bo)
    (ea : HoonMap.get bl a = some b) (hn : HoonMap.get bl o2 = Option.none) (h2 : o2 < bo) (h1 : o1 < bo)
    (hF2 : F ≤ o2) (r2 : ρ o2 = ρ a) (r1 : ρ o1 = ρ a) :
    FkI bl0 F ρ (HoonMap.put (HoonMap.put bl o2 ⟨[], b.body, b.fin⟩) a
      { b with body := [], fin := Termin.hop ⟨[], o1⟩ }) bo := by
  have hne : a ≠ o2 := fun hh => by rw [hh, hn] at ea; cases ea
  have G : ∀ u, HoonMap.get (HoonMap.put (HoonMap.put bl o2 ⟨[], b.body, b.fin⟩) a
      { b with body := [], fin := Termin.hop ⟨[], o1⟩ }) u =
      if u = a then some { b with body := [], fin := Termin.hop ⟨[], o1⟩ }
      else if u = o2 then some ⟨[], b.body, b.fin⟩ else HoonMap.get bl u := fun u => by
    rw [HoonMap.get_put, HoonMap.get_put]
  refine ⟨h.id, fun u b' e => ?_, fun u b' j e hj => ?_, fun u b' j e hj => ?_, fun df o i hs => ?_⟩
  · rw [G] at e
    by_cases ua : u = a
    · rw [ua]; exact h.lab a b ea
    · rw [if_neg ua] at e
      by_cases u2 : u = o2
      · rw [u2]; exact h2
      · rw [if_neg u2] at e; exact h.lab u b' e
  · rw [G] at e
    by_cases ua : u = a
    · rw [if_pos ua] at e; cases e
      simp only [getJmps, List.mem_singleton] at hj; subst hj; exact h1
    · rw [if_neg ua] at e
      by_cases u2 : u = o2
      · rw [if_pos u2] at e; cases e; exact h.tg a b j ea hj
      · rw [if_neg u2] at e; exact h.tg u b' j e hj
  · rw [G] at e
    by_cases ua : u = a
    · rw [if_pos ua] at e; cases e
      simp only [getJmps, List.mem_singleton] at hj; subst hj
      rw [ua]; show RFrom bl0 (ρ a) (ρ o1); rw [r1]; exact RFrom.refl _
    · rw [if_neg ua] at e
      by_cases u2 : u = o2
      · rw [if_pos u2] at e; cases e; rw [u2, r2]; exact h.edge a b j ea hj
      · rw [if_neg u2] at e; exact h.edge u b' j e hj
  · obtain ⟨o', s1, s2, s3⟩ := h.site df o i hs
    obtain ⟨b1, e1⟩ := defSite_blk s1
    have n2 : o' ≠ o2 := fun hh => by rw [hh, hn] at e1; cases e1
    by_cases oa : o' = a
    · cases i with
      | none =>
        obtain ⟨b2, e2, hp⟩ := s1
        rw [oa, ea] at e2; cases e2
        exact ⟨o', ⟨{ b with body := [], fin := Termin.hop ⟨[], o1⟩ }, by rw [G, if_pos oa], hp⟩, s2, s3⟩
      | some n =>
        obtain ⟨b2, op, e2, hop, hds⟩ := s1
        rw [oa, ea] at e2; cases e2
        exact ⟨o2, ⟨⟨[], b.body, b.fin⟩, op, by rw [G, if_neg (Ne.symm hne), if_pos rfl], hop, hds⟩,
          r2.trans (by rw [← oa]; exact s2), Or.inl hF2⟩
    · exact ⟨o', defSite_of_get (by rw [G, if_neg oa, if_neg n2]) s1, s2, s3⟩

theorem FkT.trans {ρ ρ1 ρ2 : Nat → Nat} {g g1 g2 : Comp.Gen Map} (a : FkT F rc ρ g ρ1 g1) (b : FkT F rc ρ1 g1 ρ2 g2) :
    FkT F rc ρ g ρ2 g2 where
  bo := Nat.le_trans a.bo b.bo
  agree u hu := (b.agree u (Nat.lt_of_lt_of_le hu a.bo)).trans (a.agree u hu)
  keep u x hu hx := b.keep u x hu (a.keep u x hu hx)
  cond k v hv := (b.cond k v hv).elim (a.cond k v) Or.inr

theorem FkT.same {ρ ρ' : Nat → Nat} {g g' : Comp.Gen Map} (hb : g'.blocks = g.blocks) (hc : g'.cond = g.cond)
    (hbo : g.bo ≤ g'.bo) (ha : ∀ u, u < g.bo → ρ' u = ρ u) : FkT F rc ρ g ρ' g' :=
  ⟨hbo, ha, fun u b _ h => by rw [hb]; exact h, fun k v h => Or.inl (by rw [← hc]; exact h)⟩

/-- A join's parameter stays one through a step. -/
theorem TP.step {ρ ρ' : Nat → Nat} {g g' : Comp.Gen Map}
    (hl : ∀ u b, HoonMap.get g.blocks u = some b → u < g.bo) (t : FkT F rc ρ g ρ' g') {z r : Nat}
    (h : TP F ρ g.blocks z r) : TP F ρ' g'.blocks z r := by
  obtain ⟨o', h1, ⟨b, hb, hr⟩, h3⟩ := h
  exact ⟨o', h1, ⟨b, t.keep o' b h1 hb, hr⟩, (t.agree o' (hl o' b hb)).trans h3⟩

/-! ## The steps of the loop -/

theorem oo_all {g g' : Comp.Gen Map} {a : Nat} (h : (oo : CM Map Nat) g = some (a, g')) :
    a = g.bo ∧ g'.bo = g.bo + 1 ∧ g'.blocks = g.blocks ∧ g'.drop = g.drop ∧ g'.cond = g.cond := by
  obtain ⟨rfl, rfl⟩ := Comp.oo_eq h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem copyTag_all {g g' : Comp.Gen Map} {frm : Nat} {tos : List Nat} {x : Unit}
    (h : (copyTag frm tos : CM Map Unit) g = some (x, g')) :
    g'.blocks = g.blocks ∧ g'.bo = g.bo ∧ g'.drop = g.drop ∧ g'.cond = g.cond := by
  unfold copyTag at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases e : HoonMap.get g.tags frm with
    | none => rw [e] at h; cases h
    | some r => rw [e] at h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- `+proxy` keeps the blocks and writes at most one entry of `cond`, whose definition is its register. -/
theorem proxy_fkT {r o p : Nat} {g g' : Comp.Gen Map} (e : (proxy r o : CM Map Nat) g = some (p, g')) :
    g'.blocks = g.blocks ∧ g'.bo = g.bo ∧ g'.drop = g.drop ∧
    ∀ k v, HoonMap.get g'.cond k = some v → HoonMap.get g.cond k = some v ∨ v.1 = r := by
  unfold proxy at e
  dsimp only at e
  split at e
  · cases e; exact ⟨rfl, rfl, rfl, fun k v h => Or.inl h⟩
  · cases ht : HoonMap.get g.tags o with
    | none => rw [ht] at e; cases e
    | some t =>
      rw [ht] at e; cases e
      refine ⟨rfl, rfl, rfl, fun k v h => ?_⟩
      change HoonMap.get (HoonMap.put g.cond g.re (r, t)) k = some v at h
      rw [HoonMap.get_put] at h
      by_cases hk : k = g.re
      · rw [if_pos hk] at h; cases h; exact Or.inr rfl
      · rw [if_neg hk] at h; exact Or.inl h

/-- The three blocks of `+fork-sure`: the join at the next label, the two kids at the labels handed. -/
theorem forkSure_blocks {sur : Sure S} {o o0 o1 : Nat} {g ga : Comp.Gen Map} {p : Sure S × Sure S}
    (e : (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) g = some (p, ga)) (hd : g.drop = false) :
    ga.bo = g.bo + 1 ∧ ga.drop = false ∧ ga.cond = g.cond ∧
    ga.blocks = HoonMap.put (HoonMap.put (HoonMap.put g.blocks g.bo ⟨flattenNeed sur.ned, [], Termin.hop (jmp0 o)⟩) o0
      ⟨[], [], Termin.hop ⟨(flattenNeed p.1.ned).map some, g.bo⟩⟩) o1
      ⟨[], [], Termin.hop ⟨(flattenNeed p.2.ned).map some, g.bo⟩⟩ := by
  obtain ⟨s0, s1⟩ := p
  unfold forkSure at e
  obtain ⟨⟨n0, n1⟩, gK, hK, h⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  unfold forkNeed at hK
  obtain ⟨⟨m0, m1⟩, gN, hN, h⟩ := bind_some hK
  obtain ⟨⟨k, eN⟩, -⟩ := forkNeedGo_spec _ _ _ _ _ hN
  subst eN
  simp only [bind_apply, emit_apply, Option.bind_some, pure_apply] at h
  simp only [emir, Gen.emitted, hd, Bool.false_eq_true, if_false, Option.bind_some,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **`+fork-sure` keeps the invariant**: the join `g.bo` is owned by the owner of the label `o` it hops to, and so
are the two kids. -/
theorem forkSure_fkI {sur : Sure S} {o o0 o1 : Nat} {ρ ρ' : Nat → Nat} {g ga : Comp.Gen Map} {p : Sure S × Sure S}
    (e : (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) g = some (p, ga)) (hd : g.drop = false)
    (h : FkI bl0 F ρ g.blocks g.bo) (hF : F ≤ g.bo) (l0 : o0 < g.bo) (l1 : o1 < g.bo) (ne : o0 ≠ o1) (lo : o < g.bo)
    (n0 : HoonMap.get g.blocks o0 = Option.none) (n1 : HoonMap.get g.blocks o1 = Option.none)
    (r0 : ρ o0 = ρ o) (r1 : ρ o1 = ρ o) (ha : ∀ u, u < g.bo → ρ' u = ρ u) (hb : ρ' g.bo = ρ o) :
    ga.bo = g.bo + 1 ∧ ga.drop = false ∧ FkI bl0 F ρ' ga.blocks ga.bo ∧ FkT F rc ρ g ρ' ga ∧
    (∀ u, u ≠ g.bo → u ≠ o0 → u ≠ o1 → HoonMap.get ga.blocks u = HoonMap.get g.blocks u) ∧
    (∀ r ∈ flattenNeed sur.ned, TP F ρ' ga.blocks (ρ o) r) := by
  obtain ⟨hbo, hda, hc, hbl⟩ := forkSure_blocks e hd
  have G : ∀ u, u ≠ g.bo → u ≠ o0 → u ≠ o1 → HoonMap.get ga.blocks u = HoonMap.get g.blocks u := fun u ub u0 u1 => by
    rw [hbl, HoonMap.get_put, if_neg u1, HoonMap.get_put, if_neg u0, HoonMap.get_put, if_neg ub]
  refine ⟨hbo, hda, ?_, ⟨by omega, ha, fun u b hu hx => ?_, fun k v hv => Or.inl (by rw [← hc]; exact hv)⟩, G,
    fun r hr => ⟨g.bo, hF, ⟨⟨flattenNeed sur.ned, [], Termin.hop (jmp0 o)⟩, ?_, hr⟩, hb⟩⟩
  · rw [hbl, hbo]
    refine FkI.put (FkI.put (FkI.put h hF (Nat.le_succ _) (Nat.lt_succ_self _) (h.none (Nat.le_refl _)) ha ?_)
      (Nat.le_succ_of_le hF) (Nat.le_refl _) (Nat.lt_succ_of_lt l0) ?_ (fun _ _ => rfl) ?_)
      (Nat.le_succ_of_le hF) (Nat.le_refl _) (Nat.lt_succ_of_lt l1) ?_ (fun _ _ => rfl) ?_
    · intro j hj
      simp only [getJmps, List.mem_singleton] at hj; subst hj
      refine ⟨Nat.lt_succ_of_lt lo, ?_⟩
      show RFrom bl0 (ρ' g.bo) (ρ' o)
      rw [hb, ha o lo]; exact RFrom.refl _
    · rw [HoonMap.get_put, if_neg (Nat.ne_of_lt l0)]; exact n0
    · intro j hj
      simp only [getJmps, List.mem_singleton] at hj; subst hj
      refine ⟨Nat.lt_succ_self _, ?_⟩
      show RFrom bl0 (ρ' o0) (ρ' g.bo)
      rw [hb, ha o0 l0, r0]; exact RFrom.refl _
    · rw [HoonMap.get_put, if_neg (Ne.symm ne), HoonMap.get_put, if_neg (Nat.ne_of_lt l1)]; exact n1
    · intro j hj
      simp only [getJmps, List.mem_singleton] at hj; subst hj
      refine ⟨Nat.lt_succ_self _, ?_⟩
      show RFrom bl0 (ρ' o1) (ρ' g.bo)
      rw [hb, ha o1 l1, r1]; exact RFrom.refl _
  · rw [G u (Nat.ne_of_lt (h.lab u b hx)) (fun hh => by rw [hh, n0] at hx; cases hx)
      (fun hh => by rw [hh, n1] at hx; cases hx)]
    exact hx
  · rw [hbl, HoonMap.get_put, if_neg (Nat.ne_of_gt l1), HoonMap.get_put, if_neg (Nat.ne_of_gt l0), HoonMap.get_put,
      if_pos rfl]

/-- **The `%brz` block on the proxy keeps the invariant**: the new label is owned by the owner `z` of its two
targets. -/
theorem brz_fkI {p a0 a1 z oi : Nat} {ρ ρ' : Nat → Nat} {g g' : Comp.Gen Map} (hd : g.drop = false)
    (e : (emit ⟨[], [], Termin.brz p (jmp0 a0) (jmp0 a1)⟩ : CM Map Nat) g = some (oi, g'))
    (h : FkI bl0 F ρ g.blocks g.bo) (hF : F ≤ g.bo) (h0 : a0 < g.bo) (h1 : a1 < g.bo) (r0 : ρ a0 = z) (r1 : ρ a1 = z)
    (ha : ∀ u, u < g.bo → ρ' u = ρ u) (hz : ρ' g.bo = z) :
    oi = g.bo ∧ g'.bo = g.bo + 1 ∧ g'.drop = false ∧ FkI bl0 F ρ' g'.blocks g'.bo ∧ FkT F rc ρ g ρ' g' ∧
    (∀ u, u ≠ g.bo → HoonMap.get g'.blocks u = HoonMap.get g.blocks u) := by
  obtain ⟨rfl, rfl⟩ := Comp.emit_eq hd e
  refine ⟨rfl, rfl, hd, ?_, ⟨Nat.le_succ _, ha, fun u b hu hx => ?_, fun k v hv => Or.inl hv⟩, fun u hu => ?_⟩
  · show FkI bl0 F ρ' (HoonMap.put g.blocks g.bo _) (g.bo + 1)
    refine h.put hF (Nat.le_succ _) (Nat.lt_succ_self _) (h.none (Nat.le_refl _)) ha fun j hj => ?_
    simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · refine ⟨Nat.lt_succ_of_lt h0, ?_⟩
      show RFrom bl0 (ρ' g.bo) (ρ' a0)
      rw [hz, ha a0 h0, r0]; exact RFrom.refl _
    · refine ⟨Nat.lt_succ_of_lt h1, ?_⟩
      show RFrom bl0 (ρ' g.bo) (ρ' a1)
      rw [hz, ha a1 h1, r1]; exact RFrom.refl _
  · show HoonMap.get (HoonMap.put g.blocks g.bo _) u = some b
    rw [HoonMap.get_put, if_neg (Nat.ne_of_lt (h.lab u b hx))]; exact hx
  · show HoonMap.get (HoonMap.put g.blocks g.bo _) u = _
    rw [HoonMap.get_put, if_neg hu]

/-- **`+insert-hop` keeps the invariant** at an entry `a` of the tree (an old label), a fresh `o2` with no block
and labels `o1`, `o2` owned by `a`'s owner. -/
theorem insertHop_fkI {a o1 o2 : Nat} {ρ : Nat → Nat} {g g' : Comp.Gen Map} {x : Unit} (hd : g.drop = false)
    (e : (insertHop a o1 o2 : CM Map Unit) g = some (x, g')) (h : FkI bl0 F ρ g.blocks g.bo)
    (ha : a < F) (hn : HoonMap.get g.blocks o2 = Option.none) (h2 : o2 < g.bo) (h1 : o1 < g.bo) (hF2 : F ≤ o2)
    (r2 : ρ o2 = ρ a) (r1 : ρ o1 = ρ a) :
    g'.bo = g.bo ∧ g'.drop = false ∧ FkI bl0 F ρ g'.blocks g'.bo ∧ FkT F rc ρ g ρ g' ∧
    (∃ b, HoonMap.get g.blocks a = some b) ∧
    (∀ v, v ≠ a → v ≠ o2 → HoonMap.get g'.blocks v = HoonMap.get g.blocks v) := by
  obtain ⟨b, jt, eb, -, rfl⟩ := Comp.insertHop_eq hd e
  have G : ∀ v, v ≠ a → v ≠ o2 → HoonMap.get (HoonMap.put (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) a
      { b with body := [], fin := Termin.hop ⟨[], o1⟩ }) v = HoonMap.get g.blocks v := fun v va v2 => by
    rw [HoonMap.get_put, if_neg va, HoonMap.get_put, if_neg v2]
  refine ⟨rfl, hd, h.ins eb hn h2 h1 hF2 r2 r1,
    ⟨Nat.le_refl _, fun _ _ => rfl, fun u bu hu hx => ?_, fun k v hv => Or.inl hv⟩, ⟨b, eb⟩, G⟩
  show HoonMap.get (HoonMap.put (HoonMap.put g.blocks o2 _) a _) u = some bu
  rw [G u (by omega) (fun hh => by rw [hh, hn] at hx; cases hx)]; exact hx

end Inv

/-! ## The loop -/

section Loop
variable (rc F : Nat) (bl0 : Map Blob)

set_option maxRecDepth 4096 in
mutual
/-- **`+fork`'s loop keeps the invariant** (track CF1), from kids `o0`, `o1` with no block yet that are owned by
the owner of `o`: the join's parameters are the registers of the root (`TP` at `o`'s owner), and each entry's
registers are parameters of a join owned by the entry. -/
theorem forkLoop_fkI : ∀ (l : Lazy S) (o o0 o1 : Nat) (ρ : Nat → Nat) (g g' : Comp.Gen Map) (x : Lazy S × Lazy S),
    (forkLoop rc l o o0 o1 : CM Map (Lazy S × Lazy S)) g = some (x, g') → g.drop = false →
    FkI bl0 F ρ g.blocks g.bo → F ≤ g.bo → (∀ e ∈ entries l, e.1 < F) →
    o0 < g.bo → o1 < g.bo → o0 ≠ o1 → o < g.bo →
    HoonMap.get g.blocks o0 = Option.none → HoonMap.get g.blocks o1 = Option.none → ρ o0 = ρ o → ρ o1 = ρ o →
    ∃ ρ', FkI bl0 F ρ' g'.blocks g'.bo ∧ g'.drop = false ∧ FkT F rc ρ g ρ' g' ∧
      (∀ u, u < g.bo → u ≠ o0 → u ≠ o1 → HoonMap.get g.blocks u = Option.none →
        HoonMap.get g'.blocks u = Option.none) ∧
      (∀ r ∈ flattenNeed l.sure.ned, TP F ρ' g'.blocks (ρ o) r) ∧
      ∀ e ∈ entries l, ∀ r ∈ flattenNeed e.2.sure.ned, TP F ρ' g'.blocks e.1 r
  | Lazy.mk sur fk bd, o, o0, o1, ρ, g, g', x, h, hd, hI, hF, he, l0, l1, ne, lo, n0, n1, r0, r1 => by
    rw [forkLoop] at h
    obtain ⟨hf, hb⟩ := fb_entries_mk (E := (· < F)) he
    obtain ⟨⟨s0, s1⟩, ga, ea, h⟩ := bind_some h
    obtain ⟨ρa, haa, hab⟩ : ∃ ρa : Nat → Nat, (∀ u, u < g.bo → ρa u = ρ u) ∧ ρa g.bo = ρ o :=
      ⟨fun u => if u = g.bo then ρ o else ρ u, fun u hu => if_neg (Nat.ne_of_lt hu), if_pos rfl⟩
    obtain ⟨boa, da, Ia, Ta, Ga, Pa⟩ := forkSure_fkI (rc := rc) ea hd hI hF l0 l1 ne lo n0 n1 r0 r1 haa hab
    try dsimp only at h
    obtain ⟨⟨f0, f1⟩, gb, eb, h⟩ := bind_some h
    obtain ⟨ρb, Ib, db, Tb, Nb, Pb⟩ := forkForks_fkI fk ρa ga gb _ eb da Ia (by omega) hf
    try dsimp only at h
    obtain ⟨⟨c0, c1⟩, gc, ec, h⟩ := bind_some h
    have Bb := Tb.bo
    obtain ⟨ρc, Ic, dc, Tc, Nc, Pc⟩ := forkBonds_fkI bd ρb gb gc _ ec db Ib (by omega) hb
    have eg : g' = gc := by simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
    subst eg
    refine ⟨ρc, Ic, dc, Ta.trans (Tb.trans Tc), fun u hu u0 u1 hn => ?_, fun r hr => ?_, fun e hm r hr => ?_⟩
    · exact Nc u (by omega) (Nb u (by omega) (by rw [Ga u (by omega) u0 u1]; exact hn))
    · exact ((Pa r hr).step Ia.lab Tb).step Ib.lab Tc
    · simp only [entries, List.mem_append] at hm
      rcases hm with hm | hm
      · exact Pc e hm r hr
      · exact (Pb e hm r hr).step Ib.lab Tc

/-- Its `spin-split` over the forks. -/
theorem forkForks_fkI : ∀ (fk : List (ForkE S)) (ρ : Nat → Nat) (g g' : Comp.Gen Map)
    (x : List (ForkE S) × List (ForkE S)),
    (forkForks rc fk : CM Map (List (ForkE S) × List (ForkE S))) g = some (x, g') → g.drop = false →
    FkI bl0 F ρ g.blocks g.bo → F ≤ g.bo → (∀ e ∈ forkEntries fk, e.1 < F) →
    ∃ ρ', FkI bl0 F ρ' g'.blocks g'.bo ∧ g'.drop = false ∧ FkT F rc ρ g ρ' g' ∧
      (∀ u, u < g.bo → HoonMap.get g.blocks u = Option.none → HoonMap.get g'.blocks u = Option.none) ∧
      ∀ e ∈ forkEntries fk, ∀ r ∈ flattenNeed e.2.sure.ned, TP F ρ' g'.blocks e.1 r
  | [], ρ, g, g', x, h, hd, hI, hF, he => by
    rw [forkForks] at h
    have eg : g' = g := by simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
    subst eg
    exact ⟨ρ, hI, hd, FkT.same rfl rfl (Nat.le_refl _) (fun _ _ => rfl), fun _ _ h => h,
      fun e hm => by simp [forkEntries] at hm⟩
  | ((oy, y), (on, n)) :: rest, ρ, g, g', x, h, hd, hI, hF, he => by
    rw [forkForks] at h
    obtain ⟨⟨hoy', hy⟩, ⟨hon', hn⟩, hr⟩ := fb_entries_fork (E := (· < F)) he
    have hoy : oy < F := hoy'
    have hon : on < F := hon'
    obtain ⟨o0ky, g1, e1, h⟩ := bind_some h
    obtain ⟨a1, bo1, bl1, d1, c1⟩ := oo_all e1
    obtain ⟨o1ky, g2, e2, h⟩ := bind_some h
    obtain ⟨a2, bo2, bl2, d2, c2⟩ := oo_all e2
    obtain ⟨o0kn, g3, e3, h⟩ := bind_some h
    obtain ⟨a3, bo3, bl3, d3, c3⟩ := oo_all e3
    obtain ⟨o1kn, g4, e4, h⟩ := bind_some h
    obtain ⟨a4, bo4, bl4, d4, c4⟩ := oo_all e4
    obtain ⟨oi2y, g5, e5, h⟩ := bind_some h
    obtain ⟨a5, bo5, bl5, d5, c5⟩ := oo_all e5
    obtain ⟨oi2n, g6, e6, h⟩ := bind_some h
    obtain ⟨a6, bo6, bl6, d6, c6⟩ := oo_all e6
    obtain ⟨u7, g7, e7, h⟩ := bind_some h
    obtain ⟨bl7, bo7, d7, c7⟩ := copyTag_all e7
    obtain ⟨u8, g8, e8, h⟩ := bind_some h
    obtain ⟨bl8, bo8, d8, c8⟩ := copyTag_all e8
    have BL : g8.blocks = g.blocks := by rw [bl8, bl7, bl6, bl5, bl4, bl3, bl2, bl1]
    have CD : g8.cond = g.cond := by rw [c8, c7, c6, c5, c4, c3, c2, c1]
    have D8 : g8.drop = false := by rw [d8, d7, d6, d5, d4, d3, d2, d1, hd]
    obtain ⟨ρ1, h1a, ⟨hy0, hy1, hy2⟩, hn0, hn1, hn2⟩ : ∃ ρ1 : Nat → Nat, (∀ u, u < g.bo → ρ1 u = ρ u) ∧
        (ρ1 o0ky = ρ oy ∧ ρ1 o1ky = ρ oy ∧ ρ1 oi2y = ρ oy) ∧ ρ1 o0kn = ρ on ∧ ρ1 o1kn = ρ on ∧ ρ1 oi2n = ρ on := by
      refine ⟨fun u => if u < g.bo then ρ u else if u = g.bo ∨ u = g.bo + 1 ∨ u = g.bo + 4 then ρ oy else ρ on,
        fun u hu => if_pos hu, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · exact (if_neg (by omega)).trans (if_pos (by omega))
      · exact (if_neg (by omega)).trans (if_pos (by omega))
      · exact (if_neg (by omega)).trans (if_pos (by omega))
      · exact (if_neg (by omega)).trans (if_neg (by omega))
      · exact (if_neg (by omega)).trans (if_neg (by omega))
      · exact (if_neg (by omega)).trans (if_neg (by omega))
    have I8 : FkI bl0 F ρ1 g8.blocks g8.bo := by rw [BL]; exact hI.same hF (by omega) h1a
    have T8 : FkT F rc ρ g ρ1 g8 := FkT.same BL CD (by omega) h1a
    have N8 : ∀ u, g.bo ≤ u → HoonMap.get g8.blocks u = Option.none := fun u hu => by rw [BL]; exact hI.none hu
    -- the loop at the yes kid
    obtain ⟨⟨ly0, ly1⟩, g9, e9, h⟩ := bind_some h
    obtain ⟨ρ9, I9, d9, T9, N9, PR9, PE9⟩ := forkLoop_fkI y oi2y o0ky o1ky ρ1 g8 g9 _ e9 D8 I8 (by omega) hy
      (by omega) (by omega) (by omega) (by omega) (N8 _ (by omega)) (N8 _ (by omega))
      (hy0.trans hy2.symm) (hy1.trans hy2.symm)
    have B9 := T9.bo
    -- the loop at the no kid
    try dsimp only at h
    obtain ⟨⟨ln0, ln1⟩, g10, e10, h⟩ := bind_some h
    obtain ⟨ρ10, I10, d10, T10, N10, PR10, PE10⟩ := forkLoop_fkI n oi2n o0kn o1kn ρ9 g9 g10 _ e10 d9 I9 (by omega) hn
      (by omega) (by omega) (by omega) (by omega)
      (N9 o0kn (by omega) (by omega) (by omega) (N8 _ (by omega)))
      (N9 o1kn (by omega) (by omega) (by omega) (N8 _ (by omega)))
      ((T9.agree o0kn (by omega)).trans (hn0.trans (hn2.symm.trans (T9.agree oi2n (by omega)).symm)))
      ((T9.agree o1kn (by omega)).trans (hn1.trans (hn2.symm.trans (T9.agree oi2n (by omega)).symm)))
    have B10 := T10.bo
    have R10 : ∀ u, u < g8.bo → ρ10 u = ρ1 u := fun u hu => (T10.agree u (by omega)).trans (T9.agree u hu)
    have N10' : ∀ u, g.bo ≤ u → u < g8.bo → u ≠ o0ky → u ≠ o1ky → u ≠ o0kn → u ≠ o1kn →
        HoonMap.get g10.blocks u = Option.none := fun u h1 h2 h3 h4 h5 h6 =>
      N10 u (by omega) h5 h6 (N9 u h2 h3 h4 (N8 u h1))
    -- the two proxies
    try dsimp only at h
    obtain ⟨py, g11, e11, h⟩ := bind_some h
    obtain ⟨bl11, bo11, d11, c11⟩ := proxy_fkT e11
    obtain ⟨pn, g12, e12, h⟩ := bind_some h
    obtain ⟨bl12, bo12, d12, c12⟩ := proxy_fkT e12
    have I12 : FkI bl0 F ρ10 g12.blocks g12.bo := by rw [bl12, bl11, bo12, bo11]; exact I10
    have T12 : FkT F rc ρ10 g10 ρ10 g12 := ⟨by omega, fun _ _ => rfl, fun u b _ hx => by rw [bl12, bl11]; exact hx,
      fun k v hv => (c12 k v hv).elim (c11 k v) Or.inr⟩
    have D12 : g12.drop = false := by rw [d12, d11, d10]
    -- the two `%brz` blocks
    obtain ⟨oi1y, g13, e13, h⟩ := bind_some h
    obtain ⟨ρ13, h13a, h13b⟩ : ∃ ρ13 : Nat → Nat, (∀ u, u < g12.bo → ρ13 u = ρ10 u) ∧ ρ13 g12.bo = ρ oy :=
      ⟨fun u => if u = g12.bo then ρ oy else ρ10 u, fun u hu => if_neg (Nat.ne_of_lt hu), if_pos rfl⟩
    obtain ⟨rfl, bo13, d13, I13, T13, G13⟩ := brz_fkI (rc := rc) D12 e13 I12 (by omega) (by omega) (by omega)
      ((R10 o0ky (by omega)).trans hy0) ((R10 o1ky (by omega)).trans hy1) h13a h13b
    obtain ⟨oi1n, g14, e14, h⟩ := bind_some h
    obtain ⟨ρ14, h14a, h14b⟩ : ∃ ρ14 : Nat → Nat, (∀ u, u < g13.bo → ρ14 u = ρ13 u) ∧ ρ14 g13.bo = ρ on :=
      ⟨fun u => if u = g13.bo then ρ on else ρ13 u, fun u hu => if_neg (Nat.ne_of_lt hu), if_pos rfl⟩
    have R13 : ∀ u, u < g8.bo → ρ13 u = ρ1 u := fun u hu => (h13a u (by omega)).trans (R10 u hu)
    obtain ⟨rfl, bo14, d14, I14, T14, G14⟩ := brz_fkI (rc := rc) d13 e14 I13 (by omega) (by omega) (by omega)
      ((R13 o0kn (by omega)).trans hn0) ((R13 o1kn (by omega)).trans hn1) h14a h14b
    have R14 : ∀ u, u < g8.bo → ρ14 u = ρ1 u := fun u hu => (h14a u (by omega)).trans (R13 u hu)
    have N14 : ∀ u, g.bo ≤ u → u < g8.bo → u ≠ o0ky → u ≠ o1ky → u ≠ o0kn → u ≠ o1kn →
        HoonMap.get g14.blocks u = Option.none := fun u h1 h2 h3 h4 h5 h6 => by
      rw [G14 u (by omega), G13 u (by omega), bl12, bl11]; exact N10' u h1 h2 h3 h4 h5 h6
    -- the two `+insert-hop`
    obtain ⟨u15, g15, e15, h⟩ := bind_some h
    obtain ⟨bo15, d15, I15, T15, E15, G15⟩ := insertHop_fkI (rc := rc) d14 e15 I14 hoy
      (N14 oi2y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      ((R14 oi2y (by omega)).trans (hy2.trans ((hI.id oy hoy).trans (I14.id oy hoy).symm)))
      ((h14a g12.bo (by omega)).trans (h13b.trans ((hI.id oy hoy).trans (I14.id oy hoy).symm)))
    obtain ⟨u16, g16, e16, h⟩ := bind_some h
    obtain ⟨bo16, d16, I16, T16, E16, G16⟩ := insertHop_fkI (rc := rc) d15 e16 I15 hon
      (by rw [G15 oi2n (by omega) (by omega)]
          exact N14 oi2n (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (by omega) (by omega) (by omega)
      ((R14 oi2n (by omega)).trans (hn2.trans ((hI.id on hon).trans (I14.id on hon).symm)))
      (h14b.trans ((hI.id on hon).trans (I14.id on hon).symm))
    -- the rest
    obtain ⟨⟨q0, q1⟩, g17, e17, h⟩ := bind_some h
    obtain ⟨ρ17, I17, d17, T17, N17, P17⟩ := forkForks_fkI rest ρ14 g16 g17 _ e17 d16 I16 (by omega) hr
    have eg : g' = g17 := by simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
    subst eg
    have TA : FkT F rc ρ10 g10 ρ17 g' := T12.trans (T13.trans (T14.trans (T15.trans (T16.trans T17))))
    have TB : FkT F rc ρ9 g9 ρ17 g' := T10.trans TA
    refine ⟨ρ17, I17, d17, T8.trans (T9.trans TB), fun u hu hn' => ?_, fun e hm r hr' => ?_⟩
    · have n14 : HoonMap.get g14.blocks u = Option.none := by
        rw [G14 u (by omega), G13 u (by omega), bl12, bl11]
        exact N10 u (by omega) (by omega) (by omega) (N9 u (by omega) (by omega) (by omega) (by rw [BL]; exact hn'))
      have n15 : HoonMap.get g15.blocks u = Option.none := by
        rw [G15 u (fun hh => by obtain ⟨b, hb⟩ := E15; rw [← hh, n14] at hb; cases hb) (by omega)]; exact n14
      have n16' : HoonMap.get g16.blocks u = Option.none := by
        rw [G16 u (fun hh => by obtain ⟨b, hb⟩ := E16; rw [← hh, n15] at hb; cases hb) (by omega)]; exact n15
      exact N17 u (by omega) n16'
    · simp only [forkEntries, List.mem_append, List.mem_cons] at hm
      rcases hm with ((rfl | hm) | (rfl | hm)) | hm
      · have t := (PR9 r hr').step I9.lab TB
        rw [hy2, hI.id oy hoy] at t; exact t
      · exact (PE9 e hm r hr').step I9.lab TB
      · have t := (PR10 r hr').step I10.lab TA
        rw [T9.agree oi2n (by omega), hn2, hI.id on hon] at t; exact t
      · exact (PE10 e hm r hr').step I10.lab TA
      · exact P17 e hm r hr'

/-- Its `spin-split` over the bonds. -/
theorem forkBonds_fkI : ∀ (bd : List (Nat × Lazy S)) (ρ : Nat → Nat) (g g' : Comp.Gen Map)
    (x : List (Nat × Lazy S) × List (Nat × Lazy S)),
    (forkBonds rc bd : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) g = some (x, g') → g.drop = false →
    FkI bl0 F ρ g.blocks g.bo → F ≤ g.bo → (∀ e ∈ bondEntries bd, e.1 < F) →
    ∃ ρ', FkI bl0 F ρ' g'.blocks g'.bo ∧ g'.drop = false ∧ FkT F rc ρ g ρ' g' ∧
      (∀ u, u < g.bo → HoonMap.get g.blocks u = Option.none → HoonMap.get g'.blocks u = Option.none) ∧
      ∀ e ∈ bondEntries bd, ∀ r ∈ flattenNeed e.2.sure.ned, TP F ρ' g'.blocks e.1 r
  | [], ρ, g, g', x, h, hd, hI, hF, he => by
    rw [forkBonds] at h
    have eg : g' = g := by simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
    subst eg
    exact ⟨ρ, hI, hd, FkT.same rfl rfl (Nat.le_refl _) (fun _ _ => rfl), fun _ _ h => h,
      fun e hm => by simp [bondEntries] at hm⟩
  | (ob, lb) :: rest, ρ, g, g', x, h, hd, hI, hF, he => by
    rw [forkBonds] at h
    obtain ⟨⟨hob', hl⟩, hr⟩ := fb_entries_bond (E := (· < F)) he
    have hob : ob < F := hob'
    obtain ⟨o0k, g1, e1, h⟩ := bind_some h
    obtain ⟨a1, bo1, bl1, d1, c1⟩ := oo_all e1
    obtain ⟨o1k, g2, e2, h⟩ := bind_some h
    obtain ⟨a2, bo2, bl2, d2, c2⟩ := oo_all e2
    obtain ⟨oi2, g3, e3, h⟩ := bind_some h
    obtain ⟨a3, bo3, bl3, d3, c3⟩ := oo_all e3
    obtain ⟨u4, g4, e4, h⟩ := bind_some h
    obtain ⟨bl4, bo4, d4, c4⟩ := copyTag_all e4
    have BL : g4.blocks = g.blocks := by rw [bl4, bl3, bl2, bl1]
    have CD : g4.cond = g.cond := by rw [c4, c3, c2, c1]
    have D4 : g4.drop = false := by rw [d4, d3, d2, d1, hd]
    obtain ⟨ρ1, h1a, h10, h11, h12⟩ : ∃ ρ1 : Nat → Nat, (∀ u, u < g.bo → ρ1 u = ρ u) ∧
        ρ1 o0k = ρ ob ∧ ρ1 o1k = ρ ob ∧ ρ1 oi2 = ρ ob := by
      refine ⟨fun u => if u < g.bo then ρ u else ρ ob, fun u hu => if_pos hu, ?_, ?_, ?_⟩
      · exact if_neg (by omega)
      · exact if_neg (by omega)
      · exact if_neg (by omega)
    have I4 : FkI bl0 F ρ1 g4.blocks g4.bo := by rw [BL]; exact hI.same hF (by omega) h1a
    have T4 : FkT F rc ρ g ρ1 g4 := FkT.same BL CD (by omega) h1a
    have N4 : ∀ u, g.bo ≤ u → HoonMap.get g4.blocks u = Option.none := fun u hu => by rw [BL]; exact hI.none hu
    obtain ⟨⟨k0, k1⟩, g5, e5, h⟩ := bind_some h
    obtain ⟨ρ5, I5, d5, T5, N5, PR5, PE5⟩ := forkLoop_fkI lb oi2 o0k o1k ρ1 g4 g5 _ e5 D4 I4 (by omega) hl
      (by omega) (by omega) (by omega) (by omega) (N4 _ (by omega)) (N4 _ (by omega))
      (h10.trans h12.symm) (h11.trans h12.symm)
    have B5 := T5.bo
    try dsimp only at h
    obtain ⟨p, g6, e6, h⟩ := bind_some h
    obtain ⟨bl6, bo6, d6, c6⟩ := proxy_fkT e6
    have I6 : FkI bl0 F ρ5 g6.blocks g6.bo := by rw [bl6, bo6]; exact I5
    have T6 : FkT F rc ρ5 g5 ρ5 g6 := ⟨by omega, fun _ _ => rfl, fun u b _ hx => by rw [bl6]; exact hx, c6⟩
    obtain ⟨oi1, g7, e7, h⟩ := bind_some h
    obtain ⟨ρ7, h7a, h7b⟩ : ∃ ρ7 : Nat → Nat, (∀ u, u < g6.bo → ρ7 u = ρ5 u) ∧ ρ7 g6.bo = ρ ob :=
      ⟨fun u => if u = g6.bo then ρ ob else ρ5 u, fun u hu => if_neg (Nat.ne_of_lt hu), if_pos rfl⟩
    obtain ⟨rfl, bo7, d7, I7, T7, G7⟩ := brz_fkI (rc := rc) (by rw [d6]; exact d5) e7 I6 (by omega) (by omega)
      (by omega) ((T5.agree o0k (by omega)).trans h10) ((T5.agree o1k (by omega)).trans h11) h7a h7b
    obtain ⟨u8, g8, e8, h⟩ := bind_some h
    obtain ⟨bo8, d8, I8, T8, E8, G8⟩ := insertHop_fkI (rc := rc) d7 e8 I7 hob
      (by rw [G7 oi2 (by omega), bl6]; exact N5 oi2 (by omega) (by omega) (by omega) (N4 _ (by omega)))
      (by omega) (by omega) (by omega)
      ((h7a oi2 (by omega)).trans (((T5.agree oi2 (by omega)).trans h12).trans
        ((hI.id ob hob).trans (I7.id ob hob).symm)))
      (h7b.trans ((hI.id ob hob).trans (I7.id ob hob).symm))
    obtain ⟨⟨q0, q1⟩, g9, e9, h⟩ := bind_some h
    obtain ⟨ρ9, I9, d9, T9, N9, P9⟩ := forkBonds_fkI rest ρ7 g8 g9 _ e9 d8 I8 (by omega) hr
    have eg : g' = g9 := by simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
    subst eg
    have TA : FkT F rc ρ5 g5 ρ9 g' := T6.trans (T7.trans (T8.trans T9))
    refine ⟨ρ9, I9, d9, T4.trans (T5.trans TA), fun u hu hn' => ?_, fun e hm r hr' => ?_⟩
    · have n7 : HoonMap.get g7.blocks u = Option.none := by
        rw [G7 u (by omega), bl6]; exact N5 u (by omega) (by omega) (by omega) (by rw [BL]; exact hn')
      have n8 : HoonMap.get g8.blocks u = Option.none := by
        rw [G8 u (fun hh => by obtain ⟨b, hb⟩ := E8; rw [← hh, n7] at hb; cases hb) (by omega)]; exact n7
      exact N9 u (by omega) n8
    · simp only [bondEntries, List.mem_append, List.mem_cons] at hm
      rcases hm with (rfl | hm) | hm
      · have t := (PR5 r hr').step I5.lab TA
        rw [h12, hI.id ob hob] at t; exact t
      · exact (PE5 e hm r hr').step I5.lab TA
      · exact P9 e hm r hr'
end

end Loop

/-- **`+fork` against the blocks of its start** (track CF1): an owner map `ρ` with the loop's invariant at the end
(so `FkI.lift`: no new path between old labels, and a path to a fresh label is a path to its owner); `cond` gains
only entries whose definition is `rc`; every register of the forked tree at the label `z` is a parameter of a block
at a fresh label that `z` owns. -/
theorem forkL_fkI {nex : NextL S} {rc : Nat} {g g' : Comp.Gen Map} {x : NextL S × NextL S}
    (e : (forkL nex rc : CM Map (NextL S × NextL S)) g = some (x, g')) (hd : g.drop = false)
    (hl : ∀ u b, HoonMap.get g.blocks u = some b → u < g.bo)
    (ht : ∀ u b j, HoonMap.get g.blocks u = some b → j ∈ getJmps b.fin → j.there < g.bo)
    (he : ∀ e ∈ entries nex.laz, e.1 < g.bo) (hth : nex.th.there < g.bo) :
    ∃ ρ, FkI g.blocks g.bo ρ g'.blocks g'.bo ∧
      (∀ k v, HoonMap.get g'.cond k = some v → HoonMap.get g.cond k = some v ∨ v.1 = rc) ∧
      ∀ e ∈ treeEs nex.laz nex.th.there, ∀ r ∈ flattenNeed e.2.sure.ned, TP g.bo ρ g'.blocks e.1 r := by
  unfold forkL at e
  obtain ⟨o0, g1, e1, e⟩ := bind_some e
  obtain ⟨a1, bo1, bl1, d1, c1⟩ := oo_all e1
  obtain ⟨o1, g2, e2, e⟩ := bind_some e
  obtain ⟨a2, bo2, bl2, d2, c2⟩ := oo_all e2
  split at e
  · cases e
  obtain ⟨⟨l0, l1⟩, g3, e3, e⟩ := bind_some e
  have eg : g' = g3 := by simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e; exact e.2.symm
  subst eg
  have I0 : FkI g.blocks g.bo (fun u => u) g.blocks g.bo :=
    ⟨fun _ _ => rfl, hl, ht, fun u b j hb hj => RFrom.one hb hj, fun df o i hs => ⟨o, hs, rfl, Or.inr rfl⟩⟩
  obtain ⟨ρ1, h1a, h10, h11⟩ : ∃ ρ1 : Nat → Nat, (∀ u, u < g.bo → ρ1 u = u) ∧ ρ1 o0 = nex.th.there ∧
      ρ1 o1 = nex.th.there := by
    refine ⟨fun u => if u < g.bo then u else nex.th.there, fun u hu => if_pos hu, ?_, ?_⟩
    · exact if_neg (by omega)
    · exact if_neg (by omega)
  have BL : g2.blocks = g.blocks := by rw [bl2, bl1]
  have I2 : FkI g.blocks g.bo ρ1 g2.blocks g2.bo := by rw [BL]; exact I0.same (Nat.le_refl _) (by omega) h1a
  obtain ⟨ρ3, I3, d3, T3, N3, PR3, PE3⟩ := forkLoop_fkI rc g.bo g.blocks nex.laz nex.th.there o0 o1 ρ1 g2 g' _ e3
    (by rw [d2, d1, hd]) I2 (by omega) he (by omega) (by omega) (by omega) (by omega)
    (by rw [BL]; exact I0.none (by omega)) (by rw [BL]; exact I0.none (by omega))
    (h10.trans (h1a _ hth).symm) (h11.trans (h1a _ hth).symm)
  refine ⟨ρ3, I3, fun k v hv => ?_, fun e hm r hr => ?_⟩
  · rcases T3.cond k v hv with h | h
    · exact Or.inl (by rw [← c1, ← c2]; exact h)
    · exact Or.inr h
  · rcases List.mem_cons.mp hm with rfl | hm
    · have t := PR3 r hr
      rw [h1a _ hth] at t; exact t
    · exact PE3 e hm r hr

/-! ## The field -/

section Field
variable {g0 : Comp.Gen Map} {rid : Nat} {laz0 : Lazy S}

/-- **`+fork` keeps `CondFam`** (track CF1): the field `fork` of `CondStepOpen` (`re` and `+fork` as one step, the
family before `re`), with four more hypotheses on the test register `rc`: it is past the run's start (`hre`), and
before `re` it is defined in no block (`hnd`), a register of no tree of the stack (`hnt`) and of no req need
(`hnq`).  The field's `GXl s.g.re (sarR nex.laz)` is not read. -/
theorem condFam_fork (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat)))
    (s0 s : GenSf Map) (x : NextL S × NextL S) (s' : GenSf Map)
    (hc : CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs) s0)
    (e0 : liftS (re : CM Map Nat) s0 = some (rc, s)) (hl : LL nex.laz s.g)
    (e : liftS (forkL nex rc) s = some (x, s'))
    (hre : g0.re ≤ rc) (hnd : ¬ Defd s0.g.blocks rc)
    (hnt : ∀ z, rc ∉ elsV ((nex.goal, R, γ) :: Gs) z) (hnq : rc ∉ reqPot s0.soft) :
    CondFam g0 rid laz0 ((x.1.goal, [], γ) :: (x.2.goal, [], γ) ::
      (CGoalL.next (ofSure Sure.bunt) nex.th, R, pdG (some condPd) γ rc) :: Gs) s' := by
  obtain ⟨g1, e0', rfl⟩ := liftS_some e0
  obtain ⟨g', e'', rfl⟩ := liftS_some e
  have e' : (forkL nex rc : CM Map (NextL S × NextL S)) g1 = some (x, g') := e''
  simp only [re, Option.some.injEq, Prod.mk.injEq] at e0'
  obtain ⟨hrc, hg1⟩ := e0'
  have b1 : g1.blocks = s0.g.blocks := by rw [← hg1]
  have o1 : g1.bo = s0.g.bo := by rw [← hg1]
  have c1 : g1.cond = s0.g.cond := by rw [← hg1]
  have r1 : g1.re = s0.g.re + 1 := by rw [← hg1]
  have R1 : RG g1 := by rw [← hg1]; exact ⟨hc.rg.drop, hc.rg.rk, hc.rg.lab, hc.rg.ar, hc.rg.two⟩
  have hl' : LL nex.laz g1 := hl
  have jfs : ∀ j, JFit s0.g j → JFit g1 j := fun j hj => by rw [← hg1]; exact hj
  have jth : JFit g1 nex.th := jfs _ (hc.jf _ (List.mem_cons_self ..) nex.th (List.mem_singleton_self _))
  obtain ⟨R', Fr', hth0, hth1, -, ⟨gm, hgm1, hgm2, barg, FJ'⟩, -, -⟩ := rg_forkL nex rc R1 jth (fun e he => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he; exact hl'.2 p hp) e'
  obtain ⟨ρ, I, hcd, PT⟩ := forkL_fkI e' R1.drop R1.lab (fun u b j hb hj => R1.jb u b (R1.lab u b hb) hb j hj)
    hl'.2 jth.2.1
  obtain ⟨hre1', hbo1', hcnt, -, -⟩ := kur_forkL rc dAx_defD nex g1 x g' hl' e'
  have hre1 : g1.re ≤ g'.re := hre1'
  have hcnt' : ∀ y, defD g' y + (sarR x.1.laz ++ sarR x.2.laz).count y ≤
      defD g1 y + (sarR nex.laz).count y + fr g1.re g'.re y := fun y => by
    have h : defD g' y + ([] : List Nat).count y + (sarR x.1.laz ++ sarR x.2.laz).count y ≤
        defD g1 y + ([] : List Nat).count y + (sarR nex.laz).count y + fr g1.re g'.re y := hcnt y
    simp only [List.count_nil, Nat.add_zero] at h
    exact h
  have hri : ∀ y ∈ sarR nex.laz, ∃ z, y ∈ elsV ((nex.goal, R, γ) :: Gs) z := fun y hy => by
    obtain ⟨z, hw⟩ := (tw_elEs_regs (γ := γ) (th := nex.th) (R := R)).mpr ⟨nex.laz, List.mem_cons_self .., hy⟩
    exact ⟨z, mem_elsV_cons.mpr (Or.inl hw)⟩
  have hro : ∀ df z, df ∈ elsV ((x.1.goal, [], γ) :: (x.2.goal, [], γ) ::
      (CGoalL.next (ofSure Sure.bunt) nex.th, R, pdG (some condPd) γ rc) :: Gs) z →
      df ∈ sarR x.1.laz ++ sarR x.2.laz ∨ ∃ z', df ∈ elsV ((nex.goal, R, γ) :: Gs) z' := fun df z hm => by
    rcases mem_elsV_cons.mp hm with hw | hm
    · obtain ⟨l, hl0, hy⟩ := tw_elEs_regs.mp ⟨z, hw⟩
      rw [List.mem_singleton] at hl0; subst hl0
      exact Or.inl (List.mem_append_left _ hy)
    rcases mem_elsV_cons.mp hm with hw | hm
    · obtain ⟨l, hl0, hy⟩ := tw_elEs_regs.mp ⟨z, hw⟩
      rw [List.mem_singleton] at hl0; subst hl0
      exact Or.inl (List.mem_append_right _ hy)
    rcases mem_elsV_cons.mp hm with hw | hm
    · obtain ⟨l, hl0, hw'⟩ := tw_elEs_next.mp hw
      rcases List.mem_cons.mp hl0 with rfl | hl0
      · exact absurd hw' tw_bunt_nil
      · exact Or.inr ⟨z, mem_elsV_cons.mpr (Or.inl (tw_elEs_next.mpr ⟨l, List.mem_cons_of_mem _ hl0, hw'⟩))⟩
    · exact Or.inr ⟨z, mem_elsV_cons.mpr (Or.inr hm)⟩
  have horph : ∀ df, Orph ((nex.goal, R, γ) :: Gs) g1.blocks g1.re (fun _ => reqPot s0.soft) df →
      Orph ((x.1.goal, [], γ) :: (x.2.goal, [], γ) ::
        (CGoalL.next (ofSure Sure.bunt) nex.th, R, pdG (some condPd) γ rc) :: Gs) g'.blocks g'.re
        (fun _ => reqPot s0.soft) df := fun df h =>
    Orph.keepG (s := ⟨g1, s0.soft⟩) (s' := ⟨g', s0.soft⟩) (ri := sarR nex.laz)
      (ro := sarR x.1.laz ++ sarR x.2.laz) h hre1 rfl (hcnt' df) hri (fun z hm => hro df z hm)
  have U : ∀ o o', ρ o' = o → (∀ e ∈ Labs (entries laz0), ¬ RFrom s0.g.blocks e o) →
      ∀ e ∈ Labs (entries laz0), ¬ RFrom g'.blocks e o' := fun o o' ho hn e he hr => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have hlt : p.1 < g1.bo := by have := hc.lz p hp; have := hc.bo; omega
    have t := I.lift hr
    rw [I.id _ hlt, ho, b1] at t
    exact hn _ he t
  refine ⟨R', fun el hel j hj => ?_, ?_, (show g0.re ≤ g'.re by have := hc.re; omega), hc.lz, fun el hel t ht => ?_,
    fun hd' k df tag h1 h2 h3 => ?_⟩
  · simp only [List.mem_cons] at hel
    rcases hel with rfl | rfl | rfl | hel
    · have hj' : j = x.1.th := by simpa [NextL.goal, goalJmps] using hj
      obtain ⟨args, b, hb, hp, -⟩ := FJ'.b0
      rw [hj', hth0]
      exact jfit_of_get R' hb (by rw [hp]; rfl)
    · have hj' : j = x.2.th := by simpa [NextL.goal, goalJmps] using hj
      obtain ⟨args, b, hb, hp, -⟩ := FJ'.b1
      rw [hj', hth1]
      exact jfit_of_get R' hb (by rw [hp]; rfl)
    · simp only [goalJmps, List.mem_singleton] at hj; subst hj
      exact jth.fr Fr'
    · exact (jfs j (hc.jf el (List.mem_cons_of_mem _ hel) j hj)).fr Fr'
  · show g0.bo ≤ g'.bo
    have := hc.bo; have := Fr'.bo; omega
  · -- track CU9 (the pick clause): a `%pick` goal is one of the rest of the stack; its targets are old labels,
    -- their own owners, so no new path reaches them (`U`)
    simp only [List.mem_cons] at hel
    rcases hel with rfl | rfl | rfl | hel
    · cases ht
    · cases ht
    · cases ht
    · obtain ⟨w1, ⟨b, hb⟩, w3⟩ := hc.pk el (List.mem_cons_of_mem _ hel) t ht
      have tl : t < g1.bo := by rw [o1]; exact hc.rg.lab t b hb
      obtain ⟨b', hb', -⟩ := Fr'.par t b (by rw [b1]; exact hb)
      exact ⟨w1, ⟨b', hb'⟩, U t t (I.id t tl) w3⟩
  · rcases hcd k (df, tag) h1 with h | h
    · have h1' : HoonMap.get s0.g.cond k = some (df, tag) := by rw [← c1]; exact h
      rcases hc.why hc.rg.drop k df tag h1' h2 h3 with ⟨o, w1, ⟨b, hb⟩, w3, w4⟩ | ⟨w1, w2⟩
      · have ol : o < g1.bo := by rw [o1]; exact hc.rg.lab o b hb
        rcases w4 with ⟨i, hi⟩ | ⟨hvr, hv⟩
        · obtain ⟨o', s1, s2, s3⟩ := I.site df o i (by rw [b1]; exact hi)
          refine Or.inl ⟨o', ?_, defSite_blk s1, U o o' s2 w3, Or.inl ⟨i, s1⟩⟩
          rcases s3 with s3 | s3
          · have := hc.bo; omega
          · rw [s3]; exact w1
        · have blk' : ∃ b', HoonMap.get g'.blocks o = some b' := by
            obtain ⟨b', hb', -⟩ := Fr'.par o b (by rw [b1]; exact hb); exact ⟨b', hb'⟩
          have Uo := U o o (I.id o ol) w3
          rcases mem_elsV_cons.mp hv with hw | hv
          · obtain ⟨l, hl0, hw'⟩ := tw_elEs_next.mp hw
            rcases List.mem_cons.mp hl0 with rfl | hl0
            · obtain ⟨en, hen, hz, hr⟩ := hw'
              obtain ⟨o', hF, ⟨b', hb', hp⟩, hρ⟩ := PT en hen df hr
              exact Or.inl ⟨o', by have := hc.bo; omega, ⟨b', hb'⟩, U o o' (hρ.trans hz) w3,
                Or.inl ⟨Option.none, b', hb', hp⟩⟩
            · exact Or.inl ⟨o, w1, blk', Uo, Or.inr ⟨hvr, mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr (Or.inr
                (mem_elsV_cons.mpr (Or.inl (tw_elEs_next.mpr ⟨l, List.mem_cons_of_mem _ hl0, hw'⟩))))))⟩⟩
          · exact Or.inl ⟨o, w1, blk', Uo, Or.inr ⟨hvr, mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr (Or.inr
              (mem_elsV_cons.mpr (Or.inr hv)))))⟩⟩
      · exact Or.inr ⟨w1, horph df ⟨by have := w2.1; omega, by rw [b1]; exact w2.2.1, w2.2.2⟩⟩
    · have hdf : df = rc := h
      subst hdf
      exact Or.inr ⟨hre, horph df ⟨by omega, by rw [b1]; exact hnd, fun z => ⟨hnt z, hnq⟩⟩⟩

/-- **The potential says the next register is fresh** (a general tool), at a measure that counts the definitions
(`keyDK`: `Nat.le_add_right _ _`; `addD` of one that does): `re` itself is defined in no block and is not among
the registers held. -/
theorem gxd_fresh {D : Comp.Gen Map → Nat → Nat} {g : Comp.Gen Map} {l : List Nat} (hD : defD g g.re ≤ D g g.re)
    (h : GXD D g l) : ¬ Defd g.blocks g.re ∧ g.re ∉ l := by
  have := h g.re
  rw [if_pos (Nat.le_refl _)] at this
  exact ⟨defD_zero.mp (by omega), fun hm => by have := List.count_pos_iff.mpr hm; omega⟩

/-- **`condFam_fork` from the potential before `re`** (track CF1): at a measure that counts the definitions (the
floor `keyDK`), over a list `L` that holds the req registers and the registers of every tree of the stack, the
potential of the state before `re` gives the three hypotheses on `rc` (`gxd_fresh`).  What is left beyond the field
is `g0.re ≤ s0.g.re` and that potential. -/
theorem condFam_fork_gxd (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat)))
    (s0 s : GenSf Map) (x : NextL S × NextL S) (s' : GenSf Map)
    (hc : CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs) s0)
    (e0 : liftS (re : CM Map Nat) s0 = some (rc, s)) (hl : LL nex.laz s.g)
    (e : liftS (forkL nex rc) s = some (x, s'))
    (hre : g0.re ≤ s0.g.re) {D : Comp.Gen Map → Nat → Nat} {L : List Nat}
    (hD : defD s0.g s0.g.re ≤ D s0.g s0.g.re) (gx0 : GXD D s0.g L)
    (hq : ∀ y ∈ reqPot s0.soft, y ∈ L) (ht : ∀ z, ∀ y ∈ elsV ((nex.goal, R, γ) :: Gs) z, y ∈ L) :
    CondFam g0 rid laz0 ((x.1.goal, [], γ) :: (x.2.goal, [], γ) ::
      (CGoalL.next (ofSure Sure.bunt) nex.th, R, pdG (some condPd) γ rc) :: Gs) s' := by
  have hrc : s0.g.re = rc := (Prod.mk.inj (Option.some.inj (liftS_run e0).1)).1
  subst hrc
  obtain ⟨h1, h2⟩ := gxd_fresh hD gx0
  exact condFam_fork nex _ R γ Gs s0 s x s' hc e0 hl e hre h1 (fun z hm => h2 (ht z _ hm)) (fun hm => h2 (hq _ hm))

end Field

#check @defSite_blk
#check @FkI
#check @FkT
#check @TP
#check @FkI.none
#check @FkI.lift
#check @FkI.same
#check @FkI.put
#check @FkI.ins
#check @FkT.trans
#check @FkT.same
#check @TP.step
#check @oo_all
#check @copyTag_all
#check @proxy_fkT
#check @forkSure_blocks
#check @forkSure_fkI
#check @brz_fkI
#check @insertHop_fkI
#check @forkLoop_fkI
#check @forkForks_fkI
#check @forkBonds_fkI
#check @forkL_fkI
#check @condFam_fork
#check @gxd_fresh
#check @condFam_fork_gxd

#print axioms forkL_fkI
#print axioms condFam_fork
#print axioms condFam_fork_gxd

end Raw
end SkaModel
end Formalization
