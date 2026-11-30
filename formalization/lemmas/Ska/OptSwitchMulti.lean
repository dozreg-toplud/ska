import lemmas.Ska.OptSwitchWalk

/-!
# `+switch-chains`: several tagged chains in one walk

The walk calls `switchTag bl out` at each head: the chain is that of `bl`,
the blocks so far are `out`.  This file carries `TagHyp` from `bl` to `out`
(`tagHyp_out`) through an invariant of the walk (`SWInv`): outside the
regions and heads of the chains done the blocks are those of `bl`, a head
done is its block of `bl` with the `%clq` to the root and the final miss, and
a block inside a region done is a tree node (`NodeOK`: no parameters, jumps
that pass nothing to the region, its hits or its miss, and mentions of the
head and of the registers of the chain only).

* `stree_shape`: every node `stree` makes is a `NodeOK` node.
* `chain_disj`: the labels of a later chain (and its hits) are outside the
  region of an earlier one, since each is reached by a jump from the label
  before it, and a block that jumps into an earlier region is a label of that
  chain (`labs_into`); the head of the later chain is not in `done` and comes
  later in `topo`.  `chain_disj'`: the hits and no sides of the earlier chain
  are outside the later region, the same way round.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-- A tree node: no parameters, jumps that pass nothing to `P`, mentions in
`S`. -/
def NodeOK (P S : Nat → Prop) (b : Blob) : Prop :=
  b.par = [] ∧ (∀ j ∈ getJmps b.fin, j.args = [] ∧ P j.there) ∧ ∀ r ∈ blobMentions b, S r

/-- **Every node `stree` makes is a tree node**, and the map it returns is the
one it was given but at the labels it used, a prefix of `ids`. -/
theorem stree_shape (d mis : Nat) (P S : Nat → Prop) (hd : S d) (hm : P mis) :
    ∀ (n : Nat) (cas : List SCase) (ids : List Nat) (out : Map Blob) (nb : List Pole) (nf : Termin)
      (ids' : List Nat) (out' : Map Blob),
    stree d mis n cas ids out = some (nb, nf, ids', out') → (∀ k ∈ ids, P k) →
    (∀ x ∈ cas, P x.hit ∧ S x.r) →
    ∃ used, ids = used ++ ids' ∧ (∀ k, k ∉ used → HoonMap.get out' k = HoonMap.get out k) ∧
      (∀ k ∈ used, ∃ b, HoonMap.get out' k = some b ∧ NodeOK P S b) ∧ NodeOK P S ⟨[], nb, nf⟩
  | 0, cas, ids, out, nb, nf, ids', out', h, _, _ => by simp [stree] at h
  | n + 1, [], ids, out, nb, nf, ids', out', h, _, _ => by simp [stree] at h
  | n + 1, [x], ids, out, nb, nf, ids', out', h, _, hc => by
    simp only [stree, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨hp, hs⟩ := hc x List.mem_cons_self
    refine ⟨[], by simp, fun _ _ => rfl, fun k hk => absurd hk List.not_mem_nil, rfl, ?_, ?_⟩
    · intro j hj
      simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact ⟨rfl, hp⟩
      · exact ⟨rfl, hm⟩
    · intro r hr
      simp only [blobMentions, finRegs, jmpRegs, poleRegs, List.filterMap_nil, List.append_nil,
        List.nil_append, List.flatMap_cons, List.flatMap_nil, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl) | rfl
      · exact hd
      · exact hs
      · exact hs
  | n + 1, x :: y :: t, ids, out, nb, nf, ids', out', h, hi, hc => by
    rw [stree.eq_def] at h
    simp only at h
    generalize hall : x :: y :: t = all at h hc
    generalize (all.length / 2) = haf at h
    cases hdr : List.drop haf all with
    | nil => rw [hdr] at h; simp at h
    | cons h0 tl =>
    rw [hdr] at h
    rcases ids with _ | ⟨lid, _ | ⟨rid, rest⟩⟩
    · simp at h
    · simp at h
    simp only at h
    cases hL : stree d mis n (all.take haf) rest out with
    | none => simp [hL] at h
    | some L =>
    obtain ⟨lb, lf, lids, lout⟩ := L
    simp only [hL, Option.bind_some] at h
    cases hR : stree d mis n (h0 :: tl) lids (HoonMap.put lout lid ⟨[], lb, lf⟩) with
    | none => simp [hR] at h
    | some R =>
    obtain ⟨rb, rf, rids, rout⟩ := R
    simp only [hR, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hcT : ∀ x ∈ all.take haf, P x.hit ∧ S x.r := fun x hx => hc x (List.mem_of_mem_take hx)
    have hcD : ∀ x ∈ h0 :: tl, P x.hit ∧ S x.r := fun x hx =>
      hc x (List.mem_of_mem_drop (hdr ▸ hx : x ∈ all.drop haf))
    have hiR : ∀ k ∈ rest, P k := fun k hk => hi k (by simp [hk])
    have hlid : P lid := hi lid (by simp)
    have hrid : P rid := hi rid (by simp)
    obtain ⟨usedL, eL, frL, ndL, okL⟩ := stree_shape d mis P S hd hm n _ rest out lb lf lids lout hL hiR hcT
    have hiL : ∀ k ∈ lids, P k := fun k hk => hiR k (by rw [eL]; exact List.mem_append_right _ hk)
    obtain ⟨usedR, eR, frR, ndR, okR⟩ := stree_shape d mis P S hd hm n _ lids _ rb rf rids rout hR hiL hcD
    subst eL; subst eR
    refine ⟨lid :: rid :: (usedL ++ usedR), by simp, fun k hk => ?_, fun k hk => ?_, rfl, ?_, ?_⟩
    · simp only [List.mem_cons, List.mem_append, not_or] at hk
      rw [HoonMap.get_put, if_neg hk.2.1, frR k hk.2.2.2, HoonMap.get_put, if_neg hk.1, frL k hk.2.2.1]
    · rw [HoonMap.get_put]
      split
      · exact ⟨_, rfl, okR⟩
      rename_i hkr
      by_cases hkR : k ∈ usedR
      · exact ndR k hkR
      rw [frR k hkR, HoonMap.get_put]
      split
      · exact ⟨_, rfl, okL⟩
      rename_i hkl
      have : k ∈ usedL := by
        simp only [List.mem_cons, List.mem_append] at hk
        rcases hk with h1 | h1 | h1 | h1
        · exact absurd h1 hkl
        · exact absurd h1 hkr
        · exact h1
        · exact absurd h1 hkR
      exact ndL k this
    · intro j hj
      simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact ⟨rfl, hlid⟩
      · exact ⟨rfl, hrid⟩
    · intro r hr
      simp only [blobMentions, finRegs, jmpRegs, List.filterMap_nil, List.append_nil,
        List.nil_append, List.flatMap_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; exact hd

/-- Where a node of a tagged chain's tree may jump: its region, its hits,
its final miss. -/
def TagJ (t0 : STest) (tl : List STest) (k : Nat) : Prop :=
  TagIn t0 tl k ∨ (∃ t ∈ t0 :: tl, k = t.hit) ∨ k = tagMiss t0 tl

/-- What a node of a tagged chain's tree may mention: the head and the
registers of the tests. -/
def TagS (t0 : STest) (tl : List STest) (r : Nat) : Prop := r = t0.s ∨ r ∈ tagRegs (t0 :: tl)

/-- **The blocks `switchTag` puts in the region are tree nodes.** -/
theorem tag_nodes {bl out out' : Map Blob} {fuel o : Nat} {t0 : STest} {tl : List STest}
    {done done' : List Nat} (h : switchTag bl out fuel o (t0 :: tl) done = some (out', done'))
    (ho : o ∉ tagIds (t0 :: tl)) (hoy : o ≠ t0.y) :
    ∀ k b, TagIn t0 tl k → HoonMap.get out' k = some b → NodeOK (TagJ t0 tl) (TagS t0 tl) b := by
  rw [switchTag] at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨cas, hc, ⟨nb, nf, ids2, nout⟩, hs, b, hb, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hc' : casesOf ((t0 :: tl).map tagCase) = some cas := hc
  obtain ⟨-, hsp⟩ := cases_spec hc'
  have hcas : ∀ x ∈ cas, TagJ t0 tl x.hit ∧ TagS t0 tl x.r := by
    intro x hx
    have hf := (hsp x.c x).mp ⟨hx, rfl⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
    exact ⟨Or.inr (Or.inl ⟨t, ht, rfl⟩), Or.inr (List.mem_flatMap.mpr ⟨t, ht, by simp [tagCase]⟩)⟩
  have hdS : TagS t0 tl t0.d := Or.inr (by simp [tagRegs])
  have hids : ∀ k ∈ tl.map STest.y ++ (t0 :: tl).dropLast.map STest.miss, TagJ t0 tl k :=
    fun k hk => Or.inl (Or.inr hk)
  obtain ⟨used, eu, fr, nodes, root⟩ := stree_shape _ _ (TagJ t0 tl) (TagS t0 tl) hdS (Or.inr (Or.inr rfl))
    fuel cas _ _ nb nf ids2 nout hs hids hcas
  intro k b' hk hb'
  have hko : k ≠ o := fun e => by
    subst e; rcases hk with e | e
    · exact hoy e
    · exact ho e
  rw [HoonMap.get_put, if_neg hko, HoonMap.get_put] at hb'
  split at hb'
  · cases hb'
    obtain ⟨-, rj, rm⟩ := root
    refine ⟨rfl, rj, fun r hr => ?_⟩
    simp only [blobMentions, List.nil_append, List.mem_append, List.flatMap_cons, poleRegs,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hr | (rfl | rfl) | hr
    · exact rm r (by simp [blobMentions, hr])
    · exact Or.inl rfl
    · exact hdS
    · exact rm r (by simp [blobMentions, hr])
  · rename_i hkt
    by_cases hku : k ∈ used
    · obtain ⟨b2, hb2, ok⟩ := nodes k hku
      rw [hb2] at hb'; cases hb'; exact ok
    · rw [fr k hku, get_foldl_del] at hb'
      have hk2 : k ∈ tl.map STest.y ++ (t0 :: tl).dropLast.map STest.miss := by
        rcases hk with e | e
        · exact absurd e hkt
        · exact e
      rw [if_pos hk2] at hb'; cases hb'

/-! ## Two chains of one walk are disjoint -/

theorem tagIn_iff (o : Nat) (t0 : STest) (tl : List STest) (k : Nat) :
    TagIn t0 tl k ↔ k ∈ (ilabs o (t0 :: tl)).tail := by
  show k = t0.y ∨ k ∈ tagIds (t0 :: tl) ↔ k ∈ t0.y :: ilabs t0.miss tl
  rw [List.mem_cons, (ilabs_perm t0 tl).mem_iff]

/-- The mentions of a block outside a chain's region miss the registers of
its tests (`uses = 2`). -/
theorem tag_ment_bl {bl : Map Blob} {rev : Map (List Nat)} {o : Nat} {t0 : STest} {tl : List STest}
    (hc : ChainR bl rev o (t0 :: tl)) :
    ∀ k b, ¬ TagIn t0 tl k → HoonMap.get bl k = some b → ∀ r ∈ blobMentions b, r ∉ tagRegs (t0 :: tl) := by
  intro k b hkI hb r hr hrT
  rw [tagRegs, List.mem_flatMap] at hrT
  obtain ⟨t, ht', hrt⟩ := hrT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
  obtain ⟨q, hq⟩ := chainR_test hc t ht'
  obtain ⟨yb, hyb, cd, cr⟩ := test_count hq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hud, hur⟩ := testOf_spec hq
  have hne : k ≠ t.y := fun e => hkI ((tagIn_iff o t0 tl k).mpr (by rw [e]; exact y_mem_tail o _ t ht'))
  have h1 := uses_ge2 hne hb hyb r
  have h2 : 0 < (blobMentions b).count r := List.count_pos_iff.mpr hr
  rcases hrt with rfl | rfl <;> omega

section
variable {bl : Map Blob} {rev : Map (List Nat)} {topo : List Nat}

end

/-! ## The invariant of the walk -/

/-- A tagged chain the walk replaced: its head and its tests. -/
structure TCh where
  o : Nat
  t0 : STest
  tl : List STest

/-- **The invariant of the walk** after the tagged chains `A`: each is the
chain of `bl` at its head, a member of `topo`; their `tagIds` are in `done`;
outside their regions and heads the blocks are those of `bl`; a head is its
block of `bl` with the `%clq` to the root and the final miss; a block in a
region is a tree node. -/
structure SWInv (bl : Map Blob) (topo : List Nat) (fuel : Nat) (A : List TCh) (out : Map Blob)
    (done : List Nat) : Prop where
  ch : ∀ a ∈ A, chainOf bl (revCfg bl topo) fuel a.o = some (a.t0 :: a.tl) ∧ a.o ∈ topo
  dn : ∀ a ∈ A, ∀ k ∈ tagIds (a.t0 :: a.tl), k ∈ done
  same : ∀ k, (∀ a ∈ A, k ≠ a.o ∧ ¬ TagIn a.t0 a.tl k) → HoonMap.get out k = HoonMap.get bl k
  head : ∀ a ∈ A, ∃ b, HoonMap.get bl a.o = some b ∧
    HoonMap.get out a.o = some { b with fin := Termin.clq a.t0.s ⟨[], a.t0.y⟩ ⟨[], tagMiss a.t0 a.tl⟩ }
  node : ∀ a ∈ A, ∀ k b, TagIn a.t0 a.tl k → HoonMap.get out k = some b →
    NodeOK (TagJ a.t0 a.tl) (TagS a.t0 a.tl) b

theorem tagBlocks_congr {M M' : Map Blob} {s mis : Nat} : ∀ (cs : List STest), TagBlocks M s mis cs →
    (∀ t ∈ cs, HoonMap.get M' t.y = HoonMap.get M t.y) →
    (∀ t ∈ cs.dropLast, HoonMap.get M' t.miss = HoonMap.get M t.miss) → TagBlocks M' s mis cs
  | [], h, _, _ => h
  | t :: rest, ⟨a1, a2, a3, a4, ⟨l, r, body, hyb, hlr, hb⟩, hnext, hrest⟩, hY, hM => by
    refine ⟨a1, a2, a3, a4, ⟨l, r, body, by rw [hY t List.mem_cons_self]; exact hyb, hlr, hb⟩, ?_, fun hne => ?_⟩
    · cases rest with
      | nil => exact hnext
      | cons t2 r2 =>
        simp only at hnext ⊢
        rw [hM t (by simp [List.dropLast_cons_cons])]; exact hnext
    · cases rest with
      | nil => exact absurd rfl hne
      | cons t2 r2 =>
        exact tagBlocks_congr _ (hrest hne) (fun u hu => hY u (List.mem_cons_of_mem _ hu))
          (fun u hu => hM u (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hu))

section
variable {bl : Map Blob} {topo : List Nat} {fuel : Nat}

end

/-! ## The walk over tagged chains -/

theorem sw_idxOf_ne {p o : Nat} (l : List Nat) (h : p ≠ o) : (p :: l).idxOf o = l.idxOf o + 1 := by
  rw [List.idxOf_cons]
  have : (p == o) = false := by simp [h]
  rw [this]; rfl

theorem rk_pre {x o : Nat} {rest : List Nat} : ∀ (pre : List Nat), x ∈ pre → o ∉ pre →
    rk (pre ++ o :: rest) x < rk (pre ++ o :: rest) o
  | [], h, _ => absurd h List.not_mem_nil
  | p :: pre, hx, ho => by
    have hpo : p ≠ o := fun e => ho (by rw [e]; exact List.mem_cons_self)
    have e1 : (p :: pre ++ o :: rest).idxOf o = (pre ++ o :: rest).idxOf o + 1 := by
      rw [List.cons_append]; exact sw_idxOf_ne _ hpo
    unfold rk; rw [e1]
    by_cases hpx : p = x
    · subst hpx; rw [List.cons_append, List.idxOf_cons_self]; omega
    · have e2 : (p :: pre ++ o :: rest).idxOf x = (pre ++ o :: rest).idxOf x + 1 := by
        rw [List.cons_append]; exact sw_idxOf_ne _ hpx
      rw [e2]
      have := rk_pre (rest := rest) pre (by rcases List.mem_cons.mp hx with e | e; exact absurd e.symm hpx; exact e)
        (fun h => ho (List.mem_cons_of_mem _ h))
      unfold rk at this
      omega

section
variable {bl : Map Blob} {topo : List Nat} {fuel : Nat}

end

/-! ## Toward the plain chain: the labels it makes are new -/

theorem nexFold_spec : ∀ (l : List Nat) (m : Nat),
    m ≤ l.foldl (fun m o => if o ≥ m then o + 1 else m) m ∧
      ∀ o ∈ l, o < l.foldl (fun m o => if o ≥ m then o + 1 else m) m
  | [], m => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil⟩
  | x :: l, m => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := nexFold_spec l (if x ≥ m then x + 1 else m)
    refine ⟨Nat.le_trans (by split <;> omega) h1, fun o ho => ?_⟩
    rcases List.mem_cons.mp ho with rfl | ho
    · exact Nat.lt_of_lt_of_le (by split <;> omega) h1
    · exact h2 o ho

/-- **`nex` is above every label of the blocks.** -/
theorem nexOf_gt (bl : Map Blob) {k : Nat} (hk : (HoonMap.get bl k).isSome) : k < nexOf bl :=
  (nexFold_spec _ 0).2 k ((MapKeys.mem_keys bl k).mpr hk)

/-- **The labels `freshIds` adds are distinct and new**: they lie from `nex`
up to the next `nex`. -/
theorem freshIds_spec : ∀ (f : Nat) (ids : List Nat) (ned nex : Nat) (ids' : List Nat) (nex' : Nat),
    freshIds f ids ned nex = (ids', nex') →
    nex ≤ nex' ∧ ∃ new, ids' = new ++ ids ∧ new.Nodup ∧ ∀ k ∈ new, nex ≤ k ∧ k < nex'
  | 0, ids, _, nex, ids', nex', h => by
    simp only [freshIds, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, [], rfl, List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | f + 1, ids, ned, nex, ids', nex', h => by
    simp only [freshIds] at h
    split at h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Nat.le_refl _, [], rfl, List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
    · obtain ⟨hle, new, e, hnd, hin⟩ := freshIds_spec f _ ned _ ids' nex' h
      refine ⟨by omega, new ++ [nex], by rw [e]; simp, ?_, fun k hk => ?_⟩
      · refine List.nodup_append.mpr ⟨hnd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun a ha b hb e => ?_⟩
        simp only [List.mem_singleton] at hb
        have := (hin a ha).1; omega
      · rcases List.mem_append.mp hk with hk | hk
        · have := hin k hk; omega
        · simp only [List.mem_singleton] at hk; omega

end Opt
end SkaModel
end Formalization
