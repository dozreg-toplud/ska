import lemmas.Link.Mold.Lazy
import lemmas.Link.Mold.Soft
import lemmas.Run.Model.Ska.CollapseSpecSoft
import lemmas.Compiler.TreapList
import lemmas.Hoon.LibSpin
import lemmas.Link.SfForm

/-!
# `+copy-lazy` (helper k9): what its generated scripts need besides the run

`+copy-lazy` (Hoon `desk/lib/nock-compilation.hoon`, `++  copy-lazy`) has the model `copyLazyLS`
(`lemmas/Run/Model/Ska/CollapseSpecSoft.lean`), its `+spin` gate (bell `/^1/$`) the model `mergeEntS`.  Here:
* `listNoun_way_inj_iff`: the test `=(way.e way.u.m)` of the gate on the nouns is the test of the model;
* `tagsOnce_wyt`: the model's `tagsOnce` is the Hoon's `=(~(wyt by index) (lent ents.second))`;
* `index_malt`, `seen_has`, `mergeEntsS_spin`: the model's `index`, `seen`, `mergeEntsS` as the `+malt`, `+silt` / `+has:in`
  and `+spin` of the Nock (`spin_l2` asks for `spinT`).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Comp.Lazy Hoon

theorem wayStepNoun_inj {a b : Nat × Bool} (h : wayStepNoun a = wayStepNoun b) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  cases a2 <;> cases b2 <;> simp_all [wayStepNoun, flag]

/-- The encoder of a way is injective: `=(way.e way.u.m)` on the nouns is `e.way = m.way`. -/
@[simp] theorem listNoun_way_inj_iff : ∀ {a b : LazyWay},
    listNoun wayStepNoun a = listNoun wayStepNoun b ↔ a = b
  | [], [] => by simp
  | [], _ :: _ => by simp [listNoun]
  | _ :: _, [] => by simp [listNoun]
  | x :: xs, y :: ys => by
    simp only [listNoun, Noun.cell.injEq, List.cons.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨wayStepNoun_inj h1, listNoun_way_inj_iff.mp h2⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-! ## The test `=(~(wyt by index) (lent ents.second))`: the keys of the treap are the blocks, once each -/

theorem preTap_perm {ν : Type} : ∀ t : Compiler.Tr ν, (t.pre).Perm t.tapL
  | .nil => List.Perm.nil
  | .node k v l r => by
    simp only [Compiler.Tr.pre, Compiler.Tr.tapL]
    have hl := preTap_perm l
    have hr := preTap_perm r
    refine List.Perm.trans (List.Perm.cons _ (List.Perm.append hl hr)) ?_
    refine List.Perm.trans (List.Perm.cons _ List.perm_append_comm) ?_
    exact List.perm_middle.symm

theorem treapKeys_nodup {ν : Type} (m : Compiler.TreapMap Hoon.mugF ν) : (HoonMapKeys.keys m).Nodup := by
  show ((Compiler.TreapMap.rap m).map Prod.fst).Nodup
  have hp : ((Compiler.TreapMap.rap m).map Prod.fst).Perm ((Compiler.TreapMap.tap m).map Prod.fst) :=
    (preTap_perm m.1).map Prod.fst
  rw [hp.nodup_iff, List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (Compiler.TreapMap.tap_pairwise m).imp fun h => h.1

/-- A list with no repeats inside `K` is no longer than `K`, and shorter when `K` has a repeat. -/
theorem nodup_len_le : ∀ (K l : List Nat), l.Nodup → (∀ x ∈ l, x ∈ K) →
    l.length ≤ K.length ∧ (¬ K.Nodup → l.length < K.length)
  | [], l, _, h => by
    cases l with
    | nil => simp
    | cons x _ => exact absurd (h x (List.mem_cons_self ..)) (by simp)
  | k :: K, l, hn, h => by
    have hn' : (l.erase k).Nodup := hn.erase k
    have hm' : ∀ x ∈ l.erase k, x ∈ K := by
      intro x hx
      rw [hn.mem_erase_iff] at hx
      rcases List.mem_cons.mp (h x hx.2) with e | e
      · exact absurd e hx.1
      · exact e
    have ih := nodup_len_le K (l.erase k) hn' hm'
    have hle : l.length ≤ (l.erase k).length + 1 := by
      by_cases hk : k ∈ l
      · rw [List.length_erase_of_mem hk]
        have : 0 < l.length := List.length_pos_of_mem hk
        omega
      · rw [List.erase_of_not_mem hk]; omega
    refine ⟨by simp only [List.length_cons]; omega, fun hK => ?_⟩
    rw [List.nodup_cons] at hK
    simp only [List.length_cons]
    by_cases hkK : k ∈ K
    · have h2 : ∀ x ∈ l, x ∈ K := by
        intro x hx
        rcases List.mem_cons.mp (h x hx) with e | e
        · exact e ▸ hkK
        · exact e
      have := (nodup_len_le K l hn h2).1
      omega
    · have hK' : ¬ K.Nodup := fun h' => hK ⟨hkK, h'⟩
      have := ih.2 hK'
      omega

theorem tagsOnce_iff : ∀ (K : List Nat), tagsOnce K = true ↔ K.Nodup
  | [] => by simp [tagsOnce]
  | x :: r => by
    rw [List.nodup_cons, ← tagsOnce_iff r]
    simp [tagsOnce]

/-- The keys of a treap made by `put` from the empty one along `L`: the blocks of `L`. -/
theorem foldPut_isSome {ν : Type} (o : ν → Nat) : ∀ (L : List ν) (m0 : Compiler.TreapMap Hoon.mugF ν) (k : Nat),
    (HoonMap.get ((L.map fun e => (o e, e)).foldl (fun m p => HoonMap.put m p.1 p.2) m0) k).isSome
      ↔ k ∈ L.map o ∨ (HoonMap.get m0 k).isSome
  | [], m0, k => by simp
  | e :: L, m0, k => by
    simp only [List.map_cons, List.foldl_cons]
    rw [foldPut_isSome o L _ k, HoonMap.get_put]
    by_cases hk : k = o e
    · simp [hk]
    · simp [hk]

/-- **The test of `+copy-lazy`**: `tagsOnce` of the blocks is the test `wyt = lent` on the treap of the entries. -/
theorem tagsOnce_wyt {ν : Type} (o : ν → Nat) (L : List ν) :
    tagsOnce (L.map o) = decide ((HoonMapKeys.keys ((L.map fun e => (o e, e)).foldl (fun m p => HoonMap.put m p.1 p.2)
      (HoonMap.empty : Compiler.TreapMap Hoon.mugF ν))).length = L.length) := by
  have hmem : ∀ x, x ∈ HoonMapKeys.keys ((L.map fun e => (o e, e)).foldl (fun m p => HoonMap.put m p.1 p.2)
      (HoonMap.empty : Compiler.TreapMap Hoon.mugF ν)) ↔ x ∈ L.map o := by
    intro x
    rw [HoonMapKeys.mem_keys, foldPut_isSome, HoonMap.get_empty]
    simp
  have hn := treapKeys_nodup ((L.map fun e => (o e, e)).foldl (fun m p => HoonMap.put m p.1 p.2)
      (HoonMap.empty : Compiler.TreapMap Hoon.mugF ν))
  have h1 := nodup_len_le (L.map o) _ hn (fun x hx => (hmem x).1 hx)
  rw [List.length_map] at h1
  by_cases hK : (L.map o).Nodup
  · have h2 := (nodup_len_le _ (L.map o) hK (fun x hx => (hmem x).2 hx)).1
    rw [List.length_map] at h2
    rw [(tagsOnce_iff _).mpr hK]
    exact (decide_eq_true (by omega)).symm
  · have h3 := h1.2 hK
    have : tagsOnce (L.map o) = false := by
      cases h : tagsOnce (L.map o)
      · rfl
      · exact absurd ((tagsOnce_iff _).mp h) hK
    rw [this]
    exact (decide_eq_false (by omega)).symm

/-! ## The model restated in the words of the Nock -/

/-- `index` is `+malt` of the `+turn` of `[o.e e]`. -/
theorem index_malt {S : Type} (L : List (LazyEnt S)) :
    index (Map := Compiler.TreapMap Hoon.mugF) (fun e : LazyEnt S => e.o) L
      = (L.map fun e => (e.o, e)).foldl (fun m p => HoonMap.put m p.1 p.2) HoonMap.empty := by
  simp only [index, List.foldl_map]

/-- `malt_l2` at the encoder of the pair as the `+turn` of `[o.e e]` writes it (the cell of the parts). -/
theorem maltP_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (L : List (Nat × ν)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.malt.battery (C (listNoun (fun p : Nat × ν => C (A p.1) (f p.2)) L) Pill.layer2))
      Pill.malt.battery
      = some (Tone.zero (HoonMap.toNoun f
          (L.foldl (fun m p => HoonMap.put m p.1 p.2) (HoonMap.empty : Compiler.TreapMap mugF ν)))) :=
  malt_l2 lib f L gul tr

/-- The membership test of the gate of `+skip` (bell `/^3/$`): `(~(has in seen) o.e)`. -/
def seenHas {S : Type} [HoonSet S] (s : S) (k : Nat) : Bool := decide (k ∈ HoonSet.toList s)

theorem seen_has {S : Type} [HoonSet S] {α : Type} (key : α → Nat) (l : List α) (k : Nat) :
    seen (S := S) key l k = seenHas ((l.map key).foldl HoonSet.put (HoonSet.empty : S)) k := rfl

/-- The `+spin` of `+copy-lazy` is `spinT` of its gate's model. -/
theorem mergeEntsS_spin {S : Type} [HoonSet S] (idx : Compiler.TreapMap Hoon.mugF (LazyEnt S)) :
    ∀ (L : List (LazyEnt S)), mergeEntsS idx L = fun s => spinT (fun p s => mergeEntS idx p s) L s
  | [] => by funext s; simp [mergeEntsS, spinT, pure, StateT.pure]
  | e :: L => by
    funext s
    simp only [mergeEntsS, spinT, bind, StateT.bind, pure, StateT.pure, mergeEntsS_spin idx L]
    cases mergeEntS idx e s with
    | none => rfl
    | some r =>
      simp only [Option.bind_some]
      cases spinT (fun p s => mergeEntS idx p s) L r.2 with
      | none => rfl
      | some q => rfl

/-! ## The mode of `gen` through the gate of the `+spin`

`+copy-need-make-ops` keeps the mode by the instance of the table that proves it (an induction of `copyNeed`, made
once, in that table): these two take it as an instance argument. -/

instance keepsDropS_sofpGet {Map : Type → Type} [HoonMap Map] (l : Nat) : KeepsDropS (sofpGet l : CMS Map _) :=
  ⟨fun s r h => by simp only [sofpGet, Option.some.injEq] at h; subst h; rfl⟩

instance keepsDropS_crashS {Map : Type → Type} {α : Type} : KeepsDropS (crashS : CMS Map α) :=
  ⟨fun s r h => by simp [crashS] at h⟩

/-- The last step of `mergeEnt`: a value of the model's `entNe`, the state as it was. -/
instance keepsDrop_optPair {Map : Type → Type} {α : Type} (o : Option α) :
    KeepsDrop (fun g => o.map fun x => (x, g) : CM Map α) :=
  ⟨fun g r h => by
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, _, rfl⟩ := h
    rfl⟩

instance keepsDrop_mergeEnt {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]
    [hc : ∀ l r ops, KeepsDrop (copyNeed (Map := Map) l r ops)] (idx : Map (LazyEnt S)) (e : LazyEnt S) :
    KeepsDrop (mergeEnt idx e) := by
  unfold mergeEnt; keeps_drop

instance keepsDropS_mergeEntS {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]
    [hc : ∀ l r ops, KeepsDrop (copyNeed (Map := Map) l r ops)] (idx : Map (LazyEnt S)) (e : LazyEnt S) :
    KeepsDropS (mergeEntS idx e) := by
  unfold mergeEntS; keeps_dropS

end Link
end Formalization

#print axioms Formalization.Link.listNoun_way_inj_iff
#print axioms Formalization.Link.tagsOnce_wyt
#print axioms Formalization.Link.mergeEntsS_spin
