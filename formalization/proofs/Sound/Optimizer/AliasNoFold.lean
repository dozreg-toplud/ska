import proofs.Sound.Optimizer.OptAliasResult

/-!
# `+alias` that reports no change leaves no block unreached

`+alias` walks `topo` and puts a block in its output unless `rev.gen` lists no predecessor for it; it then sets
`folded`.  It deletes an edge from `rev.gen` where it folds a two-way end (and sets `folded`), and where a `%brn`
tests a constant that is no loob (the end becomes `%bom`, both edges go).

**`aliasWalk_allReach`**: when the walk ends with `folded` unset, every member of `topo` is a block of the output
that block `0` reaches there, and the output has no other block.  The invariant of the walk (`AOut`): `folded` is
unset; every block walked is reached in `new`; an edge that `rev.gen` still lists from a block walked is a jump of
that block in `new`; `new` has the blocks walked only.
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- A block put under a label that had none keeps what was reached. -/
theorem reach_put_fresh {bl : Map Blob} {o : Nat} (b0 : Blob) (hf : HoonMap.get bl o = none) {k : Nat}
    (h : Reach bl k) : Reach (HoonMap.put bl o b0) k := by
  induction h with
  | zero => exact Reach.zero
  | @jump x b j _ hb hj ih =>
    have hx : x ≠ o := fun e => by rw [e, hf] at hb; cases hb
    exact Reach.jump ih (by rw [HoonMap.get_put, if_neg hx]; exact hb) hj

/-- **An end that `+alias` keeps without `folded`**: `folded` was unset, and a jump of the end before whose edge
`rev.gen` still lists is a jump of the end after. -/
theorem afin_live {old : Nat → Nat} {loc : AInfo} {rev : Nat → List Nat} {f : Bool} {o : Nat} {fin : Termin}
    {r : Termin × (Nat → List Nat) × Bool} (h : aliasFin old loc rev f o fin = some r) (hf : r.2.2 = false)
    (hn : ∀ o', (rev o').Nodup) :
    f = false ∧ ∀ j ∈ getJmps fin, o ∈ r.2.1 j.there → ∃ j' ∈ getJmps r.1, j'.there = j.there := by
  have byFold : ∀ go cut, r = aliasFold rev o go cut → False := fun go cut e => by
    subst e; simp [aliasFold] at hf
  cases fin with
  | clq s z o' =>
    simp only [aliasFin] at h
    split at h
    · cases h
    · obtain ⟨ic, -, e⟩ := Option.map_eq_some_iff.mp h
      try dsimp only at e
      split at e
      · exact (byFold _ _ e.symm).elim
      · split at e
        · exact (byFold _ _ e.symm).elim
        · subst e; exact ⟨hf, fun j hj _ => ⟨j, hj, rfl⟩⟩
  | eqq l r' z o' =>
    simp only [aliasFin] at h
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨hf, fun j hj _ => ⟨j, hj, rfl⟩⟩
      · cases h; exact (byFold _ _ rfl).elim
  | brn s z o' =>
    simp only [aliasFin] at h
    split at h
    · cases h
    · obtain ⟨ic, -, e⟩ := Option.map_eq_some_iff.mp h
      try dsimp only at e
      split at e
      · split at e
        · subst e; cases hf
        · subst e; exact ⟨hf, fun j hj _ => ⟨j, hj, rfl⟩⟩
      · exact (byFold _ _ e.symm).elim
      · exact (byFold _ _ e.symm).elim
      · subst e
        refine ⟨hf, fun j hj hm => ?_⟩
        exfalso
        simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact awr_del_gone (awr_del_nodup hn) hm
        · exact awr_del_gone hn (awr_del_sub hm)
  | brz s z o' =>
    simp only [aliasFin] at h
    split at h
    · cases h
    · obtain ⟨ic, -, e⟩ := Option.map_eq_some_iff.mp h
      try dsimp only at e
      split at e
      · subst e; exact ⟨hf, fun j hj _ => ⟨j, hj, rfl⟩⟩
      · exact (byFold _ _ e.symm).elim
      · exact (byFold _ _ e.symm).elim
  | hop t =>
    simp only [aliasFin, Option.some.injEq] at h; subst h
    refine ⟨hf, fun j hj _ => ?_⟩
    simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst hj
    exact ⟨⟨j.args.map (Option.map old), j.there⟩, by simp [getJmps], rfl⟩
  | jmp => simp only [aliasFin, Option.some.injEq] at h; subst h; exact ⟨hf, fun j hj => by simp [getJmps] at hj⟩
  | jmf => simp only [aliasFin, Option.some.injEq] at h; subst h; exact ⟨hf, fun j hj => by simp [getJmps] at hj⟩
  | jsp => simp only [aliasFin, Option.some.injEq] at h; subst h; exact ⟨hf, fun j hj => by simp [getJmps] at hj⟩
  | jsf => simp only [aliasFin, Option.some.injEq] at h; subst h; exact ⟨hf, fun j hj => by simp [getJmps] at hj⟩
  | don => simp only [aliasFin, Option.some.injEq] at h; subst h; exact ⟨hf, fun j hj => by simp [getJmps] at hj⟩
  | dox => simp only [aliasFin, Option.some.injEq] at h; subst h; exact ⟨hf, fun j hj => by simp [getJmps] at hj⟩
  | bom => simp only [aliasFin, Option.some.injEq] at h; subst h; exact ⟨hf, fun j hj => by simp [getJmps] at hj⟩
  | lti => simp only [aliasFin, Option.some.injEq] at h; subst h; exact ⟨hf, fun j hj _ => ⟨j, hj, rfl⟩⟩

/-- **The walk of `+alias` so far, with `folded` unset.** -/
structure AOut (bl : Map Blob) (topo pre : List Nat) (g : AGen Map) : Prop where
  arev : ARev bl topo pre g
  nf : g.folded = false
  all : ∀ p ∈ pre, Reach g.new p
  edge : ∀ o' p, p ∈ g.rev o' → p ∈ pre →
    ∃ b' j', HoonMap.get g.new p = some b' ∧ j' ∈ getJmps b'.fin ∧ j'.there = o'
  keys : ∀ k, (HoonMap.get g.new k).isSome → k ∈ pre

/-- One block of the walk does not unset `folded`. -/
theorem ablock_folded {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {o : Nat} {g g' : AGen Map}
    (h : aliasBlock pick nargs bl g o = some g') (hf : g'.folded = false) (hn : ∀ o', (g.rev o').Nodup) :
    g.folded = false := by
  unfold aliasBlock at h
  dsimp only at h
  split at h
  · obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp h
    cases hf
  · obtain ⟨info, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨imms, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨edges, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨loc0, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rb, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rf, hfin, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (afin_live hfin hf hn).1

/-- **One block of the walk keeps `AOut`**, where `folded` stays unset. -/
theorem aout_step {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {pre l : List Nat} {o : Nat}
    {g g' : AGen Map} (ht : TopoOK bl (pre ++ o :: l)) (hi : AOut bl (pre ++ o :: l) pre g)
    (h : aliasBlock pick nargs bl g o = some g') (hf : g'.folded = false) :
    AOut bl (pre ++ o :: l) (pre ++ [o]) g' := by
  obtain ⟨hA', -⟩ := arev_step ht hi.arev h
  have hop : o ∉ pre := fun hm =>
    (List.nodup_append.mp ht.1).2.2 o hm o List.mem_cons_self rfl
  have hfresh : HoonMap.get g.new o = none := by
    cases e : HoonMap.get g.new o with
    | none => rfl
    | some b => exact absurd (hi.keys o (by rw [e]; rfl)) hop
  unfold aliasBlock at h
  dsimp only at h
  split at h
  · obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp h
    cases hf
  · rename_i hd
    obtain ⟨info, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨imms, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨edges, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨loc0, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rb, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rf, hfin, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n1, n2⟩ := awr_fin hfin hi.arev.nodup
    obtain ⟨-, live⟩ := afin_live hfin hf hi.arev.nodup
    have hRo : Reach g.new o := by
      by_cases e : g.rev o = []
      · have : o = 0 := Classical.byContradiction fun ne => hd ⟨e, ne⟩
        rw [this]; exact Reach.zero
      · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ e
        obtain ⟨hpt, b0, j, hb0, hj, he⟩ := hi.arev.sound o p hp
        have hpre := awr_pre ht hpt hb0 hj he
        obtain ⟨b', j', hb', hj', he'⟩ := hi.edge o p hp hpre
        have := Reach.jump (hi.all p hpre) hb' hj'
        rwa [he'] at this
    refine ⟨hA', hf, fun p hp => ?_, fun o' p hp hpre => ?_, fun k hk => ?_⟩
    · show Reach (HoonMap.put g.new o _) p
      rcases List.mem_append.mp hp with hp | hp
      · exact reach_put_fresh _ hfresh (hi.all p hp)
      · simp only [List.mem_singleton] at hp
        subst hp; exact reach_put_fresh _ hfresh hRo
    · show ∃ b' j', HoonMap.get (HoonMap.put g.new o _) p = some b' ∧ _
      rcases List.mem_append.mp hpre with hpre | hpre
      · obtain ⟨b', j', hb', hj', he'⟩ := hi.edge o' p (n2 o' p hp) hpre
        have hpo : p ≠ o := fun e => hop (e ▸ hpre)
        exact ⟨b', j', by rw [HoonMap.get_put, if_neg hpo]; exact hb', hj', he'⟩
      · simp only [List.mem_singleton] at hpre
        subst hpre
        obtain ⟨-, b0, j, hb0, hj, he⟩ := hi.arev.sound o' p (n2 o' p hp)
        rw [hb] at hb0; cases hb0
        obtain ⟨j', hj', he'⟩ := live j hj (he ▸ hp)
        exact ⟨_, j', by rw [HoonMap.get_put, if_pos rfl], hj', he'.trans he⟩
    · have hk' : (HoonMap.get (HoonMap.put g.new o
          ({ par := b.par, body := rb.1, fin := rf.1 } : Blob)) k).isSome := hk
      rw [HoonMap.get_put] at hk'
      by_cases ek : k = o
      · subst ek; simp
      · rw [if_neg ek] at hk'
        exact List.mem_append_left _ (hi.keys k hk')

/-- The rest of the walk does not unset `folded`, and keeps `AOut`. -/
theorem aout_walk {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} :
    ∀ (l pre : List Nat) (g g' : AGen Map), TopoOK bl (pre ++ l) → ARev bl (pre ++ l) pre g →
      aliasWalk pick nargs bl l g = some g' → g'.folded = false →
      g.folded = false ∧ (AOut bl (pre ++ l) pre g → AOut bl (pre ++ l) (pre ++ l) g')
  | [], pre, g, g', _, _, h, hf => by
    simp only [aliasWalk, Option.some.injEq] at h; subst h
    exact ⟨hf, fun hi => by rw [List.append_nil]; rw [List.append_nil] at hi; exact hi⟩
  | o :: l, pre, g, g', ht, hA, h, hf => by
    simp only [aliasWalk] at h
    obtain ⟨g1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hA1, -⟩ := arev_step ht hA h1
    have ht' : TopoOK bl ((pre ++ [o]) ++ l) := by rw [List.append_assoc]; exact ht
    have hA1' : ARev bl ((pre ++ [o]) ++ l) (pre ++ [o]) g1 := by rw [List.append_assoc]; exact hA1
    obtain ⟨hf1, K⟩ := aout_walk l (pre ++ [o]) g1 g' ht' hA1' h hf
    refine ⟨ablock_folded h1 hf1 hA.nodup, fun hi => ?_⟩
    have s1 := aout_step ht hi h1 hf1
    have s1' : AOut bl ((pre ++ [o]) ++ l) (pre ++ [o]) g1 := by rw [List.append_assoc]; exact s1
    have := K s1'
    rwa [List.append_assoc] at this

/-- **`+alias` that reports no change**: every member of `topo` is reached in the blocks after, and they have
no other block. -/
theorem aliasWalk_allReach {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {topo : List Nat}
    {rev : Map (List Nat)} {g' : AGen Map} (ht : TopoOK bl topo) (hr : RevSound bl topo rev)
    (h : aliasWalk pick nargs bl topo (aliasInit rev) = some g') (hf : g'.folded = false) :
    (∀ p ∈ topo, Reach g'.new p) ∧ ∀ k, (HoonMap.get g'.new k).isSome → k ∈ topo := by
  have hA := arev_init (Map := Map) hr
  have h0 : AOut bl ([] ++ topo) [] (aliasInit (Map := Map) rev) :=
    ⟨hA, rfl, fun p hp => absurd hp List.not_mem_nil, fun _ p _ hp => absurd hp List.not_mem_nil,
      fun k hk => by simp [aliasInit, HoonMap.get_empty] at hk⟩
  obtain ⟨-, K⟩ := aout_walk topo [] (aliasInit rev) g' (by simpa using ht) (by simpa using hA) h hf
  have := K h0
  simp only [List.nil_append] at this
  exact ⟨this.all, this.keys⟩

end Opt
end SkaModel
end Formalization
