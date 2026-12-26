import proofs.Total.ScanLoop
import proofs.Sound.Analysis.TarjanSound

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The poke's `+tarjan` and SCC loop return

The tail of `+ska-poke` (Hoon 1938 to 1983), in the model `newSccs` of `ScanLoop.lean` and `PokeF.sccLoop`:

* `newGraph_nodup`, `mem_kids_new`: the graph of `new-code` has distinct keys, and the kids of a new bell are
  those of its `calls` that are new;
* **`newSccs_ret`**: `+tarjan` returns on it (`tarjanM_spec`, `proofs/Sound/Analysis/TarjanSound.lean`), and the list it gives,
  flopped, is `TjSpec`: each component a class of the graph, each new bell in one component, no member of an earlier
  component with a kid in a later one, CALLEES FIRST;
* **`scanTail_ret`**: on the table a poke leaves (`InvB`, (CALLS-COVER)), from flags that cover the old table, the SCC
  loop returns, and the flags it WROTE cover the new table: every bell of `code.long-ska` has its `pure` and `total`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.PokeM Formalization.SkaModel.PokeF Formalization.Tarjan

variable {M : Type → Type → Type} [Treap M] {R H : Type}

/-! ## Lists of a treap -/

theorem mem_rapKeys {ν : Type} (m : M Bell ν) (b : Bell) : b ∈ rapKeys m ↔ ∃ v, Treap.get m b = some v := by
  unfold rapKeys
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact ⟨p.2, (Treap.mem_rap m p.1 p.2).mp hp⟩
  · rintro ⟨v, hv⟩
    exact List.mem_map.mpr ⟨(b, v), (Treap.mem_rap m b v).mpr hv, rfl⟩

theorem mem_tapKeys {ν : Type} (m : M Bell ν) (b : Bell) : b ∈ tapKeys m ↔ ∃ v, Treap.get m b = some v := by
  unfold tapKeys
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact ⟨p.2, (Treap.mem_tap m p.1 p.2).mp hp⟩
  · rintro ⟨v, hv⟩
    exact List.mem_map.mpr ⟨(b, v), (Treap.mem_tap m b v).mpr hv, rfl⟩

theorem mem_rap_silt (l : List Bell) (b : Bell) : b ∈ rapKeys (Treap.silt l : M Bell Unit) ↔ b ∈ l := by
  rw [mem_rapKeys, ← Treap.has_iff, Treap.has_silt]

/-- A fold of `put` of a function of the values of a list with one value a key. -/
theorem get_foldl_putMap {α β : Type} (g : α → β) : ∀ (l : List (Bell × α)) (acc : M Bell β) (b : Bell),
    (∀ p ∈ l, ∀ q ∈ l, p.1 = q.1 → p.2 = q.2) →
    Treap.get (l.foldl (fun acc p => Treap.put acc p.1 (g p.2)) acc) b =
      match l.find? (fun p => decide (p.1 = b)) with
      | some p => some (g p.2)
      | none => Treap.get acc b
  | [], acc, b, _ => rfl
  | e :: l, acc, b, hf => by
    simp only [List.foldl_cons]
    rw [get_foldl_putMap g l _ b (fun p hp q hq => hf p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq))]
    by_cases he : e.1 = b
    · simp only [List.find?_cons, he, decide_true]
      cases hl : l.find? (fun p => decide (p.1 = b)) with
      | none => simp [Treap.get_put, he]
      | some p =>
        have hp := List.find?_some hl
        have hpm := List.mem_of_find?_eq_some hl
        simp only [decide_eq_true_eq] at hp
        have := hf e List.mem_cons_self p (List.mem_cons_of_mem _ hpm) (he.trans hp.symm)
        simp [this]
    · have hd : decide (e.1 = b) = false := decide_eq_false he
      simp only [List.find?_cons, hd]
      cases hl : l.find? (fun p => decide (p.1 = b)) with
      | none => simp [Treap.get_put, Ne.symm he]
      | some p => rfl

theorem find_rap {ν : Type} (m : M Bell ν) (b : Bell) :
    ((Treap.rap m).find? (fun p => decide (p.1 = b))).map Prod.snd = Treap.get m b := by
  cases hl : (Treap.rap m).find? (fun p => decide (p.1 = b)) with
  | some p =>
    have hp := List.find?_some hl
    simp only [decide_eq_true_eq] at hp
    have := (Treap.mem_rap m p.1 p.2).mp (List.mem_of_find?_eq_some hl)
    rw [hp] at this
    simp [this]
  | none =>
    cases hg : Treap.get m b with
    | none => rfl
    | some v =>
      have := List.find?_eq_none.mp hl (b, v) ((Treap.mem_rap m b v).mpr hg)
      simp at this

theorem rap_fun {ν : Type} (m : M Bell ν) : ∀ p ∈ Treap.rap m, ∀ q ∈ Treap.rap m, p.1 = q.1 → p.2 = q.2 := by
  intro p hp q hq e
  have h1 := (Treap.mem_rap m p.1 p.2).mp hp
  have h2 := (Treap.mem_rap m q.1 q.2).mp hq
  rw [e, h2] at h1
  exact (Option.some.inj h1).symm

/-- **`new-code`, by bell**: the entry of the new table, for a bell with no entry in the old one. -/
theorem get_newCodeOf (old new : M Bell (VarEntry M)) (b : Bell) :
    Treap.get (newCodeOf old new) b = if Treap.has old b = true then none else Treap.get new b := by
  have e2 := foldl_putIf new (Treap.has old) (Treap.rap new) Treap.empty (rap_ok new) b
  unfold newCodeOf
  rw [e2, any_rap]
  cases Treap.has old b <;> cases hg : Treap.get new b <;> simp [Treap.get_empty]

/-- **The jug of `+tarjan`, by bell.** -/
theorem get_newJug (nc : M Bell (VarEntry M)) (b : Bell) :
    Treap.get (newJug nc) b =
      (Treap.get nc b).map fun e => Treap.silt ((tapKeys e.calls).filter fun c => Treap.has nc c) := by
  unfold newJug
  rw [get_foldl_putMap (fun (e : VarEntry M) => (Treap.silt ((tapKeys e.calls).filter fun c => Treap.has nc c) :
    M Bell Unit)) (Treap.rap nc) Treap.empty b (rap_fun nc), ← find_rap nc b]
  cases (Treap.rap nc).find? (fun p => decide (p.1 = b)) <;> simp [Treap.get_empty]

/-! ## `onceK` -/

theorem onceK_sub : ∀ (G : Gr Bell) (q : Bell × List Bell), q ∈ onceK G → q ∈ G
  | [], _, h => h
  | p :: G, q, h => by
    simp only [onceK, List.mem_cons, List.mem_filter] at h
    rcases h with h | ⟨h, -⟩
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (onceK_sub G q h)

theorem onceK_key : ∀ (G : Gr Bell) (p : Bell × List Bell), p ∈ G → ∃ q ∈ onceK G, q.1 = p.1
  | [], _, h => nomatch h
  | p0 :: G, p, h => by
    by_cases e : p.1 = p0.1
    · exact ⟨p0, List.mem_cons_self, e.symm⟩
    · rcases List.mem_cons.mp h with h | h
      · exact absurd (h ▸ rfl) e
      · obtain ⟨q, hq, hqe⟩ := onceK_key G p h
        refine ⟨q, ?_, hqe⟩
        simp only [onceK, List.mem_cons, List.mem_filter]
        exact Or.inr ⟨hq, by simpa [hqe] using e⟩

theorem onceK_nodup : ∀ (G : Gr Bell), ((onceK G).map Prod.fst).Nodup
  | [] => List.nodup_nil
  | p :: G => by
    simp only [onceK, List.map_cons, List.nodup_cons, List.mem_map, List.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, ⟨-, hq⟩, e⟩
      simp [e] at hq
    · exact ((onceK_nodup G).sublist (List.Sublist.map _ List.filter_sublist))

/-! ## The graph of `new-code` -/

theorem newGraph_nodup (nc : M Bell (VarEntry M)) : ((newGraph nc).map Prod.fst).Nodup := onceK_nodup _

/-- An entry of the graph is a new bell with the kids the jug gives it. -/
theorem newGraph_mem {nc : M Bell (VarEntry M)} {p : Bell × List Bell} (h : p ∈ newGraph nc) :
    ∃ e, Treap.get nc p.1 = some e ∧
      p.2 = rapKeys (Treap.silt ((tapKeys e.calls).filter fun c => Treap.has nc c) : M Bell Unit) := by
  have h1 := onceK_sub _ _ h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
  have hg := (Treap.mem_rap _ q.1 q.2).mp hq
  rw [get_newJug] at hg
  obtain ⟨e, he, hq2⟩ := Option.map_eq_some_iff.mp hg
  exact ⟨e, he, by rw [← hq2]⟩

/-- Every new bell is a key of the graph. -/
theorem newGraph_key {nc : M Bell (VarEntry M)} {b : Bell} {e : VarEntry M} (h : Treap.get nc b = some e) :
    ∃ p ∈ newGraph nc, p.1 = b := by
  have hg : Treap.get (newJug nc) b =
      some (Treap.silt ((tapKeys e.calls).filter fun c => Treap.has nc c)) := by
    rw [get_newJug, h]; rfl
  have hm := (Treap.mem_rap _ _ _).mpr hg
  exact onceK_key _ (b, rapKeys (Treap.silt ((tapKeys e.calls).filter fun c => Treap.has nc c) : M Bell Unit))
    (List.mem_map.mpr ⟨_, hm, rfl⟩)

/-- **The kids of a new bell**: the members of its `calls` that are new. -/
theorem mem_kids_new {nc : M Bell (VarEntry M)} {b : Bell} {e : VarEntry M} (h : Treap.get nc b = some e)
    (c : Bell) : c ∈ kidsOf (newGraph nc) b ↔ Treap.has e.calls c = true ∧ Treap.has nc c = true := by
  obtain ⟨p, hp, rfl⟩ := newGraph_key h
  rw [kidsOf_key (newGraph_nodup nc) p hp]
  obtain ⟨e', he', hp2⟩ := newGraph_mem hp
  rw [h] at he'
  cases he'
  rw [hp2, mem_rap_silt, List.mem_filter]
  unfold tapKeys
  rw [mem_tap_keys]

/-- A vertex of the graph is a new bell. -/
theorem newGraph_vert {nc : M Bell (VarEntry M)} {u : Bell} (h : u ∈ tjVerts (newGraph nc)) :
    ∃ e, Treap.get nc u = some e := by
  obtain ⟨p, hp, hu⟩ := mem_tjVerts.mp h
  obtain ⟨e, he, hp2⟩ := newGraph_mem hp
  rcases hu with rfl | hu
  · exact ⟨e, he⟩
  · rw [hp2, mem_rap_silt, List.mem_filter] at hu
    exact (Treap.has_iff _ _).mp hu.2

theorem newGraph_vert_of {nc : M Bell (VarEntry M)} {b : Bell} {e : VarEntry M} (h : Treap.get nc b = some e) :
    b ∈ tjVerts (newGraph nc) := by
  obtain ⟨p, hp, rfl⟩ := newGraph_key h
  exact mem_tjVerts.mpr ⟨p, hp, Or.inl rfl⟩

/-- **`+tarjan` on the new code returns**, and its list is `TjSpec` of the graph. -/
theorem newSccs_ret (nc : M Bell (VarEntry M)) :
    ((Treap.tap nc).isEmpty = true ∧ newSccs nc = some []) ∨
      ∃ L, TjSpec (newGraph nc) L ∧
        newSccs nc = some (L.reverse.map fun S => (Treap.silt S : M Bell Unit)) := by
  unfold newSccs
  cases ht : (Treap.tap nc).isEmpty with
  | true => exact Or.inl ⟨rfl, by simp⟩
  | false =>
    right
    have hne : newGraph nc ≠ [] := by
      cases hl : Treap.tap nc with
      | nil => rw [hl] at ht; cases ht
      | cons x l =>
        have hx : Treap.get nc x.1 = some x.2 := (Treap.mem_tap nc x.1 x.2).mp (by rw [hl]; exact List.mem_cons_self)
        obtain ⟨p, hp, -⟩ := newGraph_key hx
        intro e0
        rw [e0] at hp
        cases hp
    obtain ⟨L, hL, hs⟩ := tarjanM_spec (newGraph nc) hne (newGraph_nodup nc)
    exact ⟨L, hs, by simp [hL]⟩

/-! ## The SCC loop -/

/-- The position of a kid in the flopped list of `+tarjan`: not behind its caller. -/
theorem flop_split {G : Gr Bell} {Lr l1 r0 : List (List Bell)} {S0 X : List Bell}
    (hf : ∀ i j, i < j → ∀ (hi : i < Lr.length) (hj : j < Lr.length), ∀ b ∈ Lr[i], ∀ c ∈ Lr[j], c ∉ kidsOf G b)
    (hs : Lr = l1 ++ S0 :: r0) {b c : Bell} (hb : b ∈ S0) (hX : X ∈ r0) (hc : c ∈ X) : c ∉ kidsOf G b := by
  subst hs
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hX
  have hi : l1.length < (l1 ++ S0 :: r0).length := by simp
  have hj : l1.length + (k + 1) < (l1 ++ S0 :: r0).length := by simp; omega
  have e1 : (l1 ++ S0 :: r0)[l1.length]'hi = S0 := by simp
  have e2 : (l1 ++ S0 :: r0)[l1.length + (k + 1)]'hj = r0[k] := by
    rw [List.getElem_append_right (by omega)]
    simp
  exact hf l1.length (l1.length + (k + 1)) (by omega) hi hj b (by rw [e1]; exact hb) c (by rw [e2]; exact hc)

/-- **The SCC loop of the poke returns, and the flags it writes cover the code table.**  `old` is `code.long-ska`
before the poke, `L'` the `LongB` that `skaPokeB` leaves; `fl` the flags before the loop, by bell. -/
theorem scanTail_ret {lib : Lib} {old : M Bell (VarEntry M)} {L' : LongB M} (hB : InvB lib L')
    (hcov : CallsCover L'.code) (fl : FlagTab)
    (hfl : ∀ b, Treap.has old b = true → ∃ p, fl b = some p) :
    ∃ sccs fl', newSccs (newCodeOf old L'.code) = some sccs ∧
      sccLoop (realOf L'.code) fl (sccs.map rapKeys) = some fl' ∧
      (∀ b, (∃ e, Treap.get L'.code b = some e) → ∃ p, fl' b = some p) ∧
      ∀ b, (∃ p, fl' b = some p) →
        (∃ p, fl b = some p) ∨ ∃ e, Treap.get (newCodeOf old L'.code) b = some e := by
  have hnc := get_newCodeOf old L'.code
  rcases newSccs_ret (newCodeOf old L'.code) with ⟨hemp, hs⟩ | ⟨L, hspec, hs⟩
  · refine ⟨[], fl, hs, rfl, fun b hb => ?_, fun b hb => Or.inl hb⟩
    obtain ⟨e, he⟩ := hb
    cases ho : Treap.has old b with
    | true => exact hfl b ho
    | false =>
      have hg : Treap.get (newCodeOf old L'.code) b = some e := by rw [hnc, ho]; simpa using he
      have hm := (Treap.mem_tap _ _ _).mpr hg
      rw [List.isEmpty_iff.mp hemp] at hm
      cases hm
  · -- the loop on the lookups
    have hmemf : ∀ (S : List Bell) (x : Bell),
        x ∈ ((rapKeys (M := M) (ν := Unit)) ∘ fun S => (Treap.silt S : M Bell Unit)) S ↔ x ∈ S :=
      fun S x => mem_rap_silt S x
    have hvert : ∀ b, b ∈ L.reverse.flatten ↔ ∃ e, Treap.get (newCodeOf old L'.code) b = some e := by
      intro b
      have hc := hspec.2.1 b
      constructor
      · intro hb
        have hb' : b ∈ L.flatten := by
          obtain ⟨S, hS, hbS⟩ := List.mem_flatten.mp hb
          exact List.mem_flatten.mpr ⟨S, List.mem_reverse.mp hS, hbS⟩
        have hpos : 0 < L.flatten.count b := List.count_pos_iff.mpr hb'
        by_cases hv : b ∈ tjVerts (newGraph (newCodeOf old L'.code))
        · exact newGraph_vert hv
        · rw [ite_eq_right hv] at hc; omega
      · rintro ⟨e, he⟩
        rw [ite_eq_left (newGraph_vert_of he)] at hc
        obtain ⟨S, hS, hbS⟩ := List.mem_flatten.mp (List.count_pos_iff.mp (by omega : 0 < L.flatten.count b))
        exact List.mem_flatten.mpr ⟨S, List.mem_reverse.mpr hS, hbS⟩
    have hmapflat : ∀ (l : List (List Bell)) (x : Bell),
        x ∈ (l.map ((rapKeys (M := M) (ν := Unit)) ∘ fun S => (Treap.silt S : M Bell Unit))).flatten ↔
          x ∈ l.flatten := by
      intro l x
      simp only [List.mem_flatten, List.mem_map]
      constructor
      · rintro ⟨_, ⟨S, hS, rfl⟩, hx⟩
        exact ⟨S, hS, (hmemf S x).mp hx⟩
      · rintro ⟨S, hS, hx⟩
        exact ⟨_, ⟨S, hS, rfl⟩, (hmemf S x).mpr hx⟩
    obtain ⟨Gf, hG, hGf⟩ := sccLoop_ret (realOf L'.code)
      (L.reverse.map ((rapKeys (M := M) (ν := Unit)) ∘ fun S => (Treap.silt S : M Bell Unit)))
      fl (by
        intro D S rest hsplit b hb
        obtain ⟨l1, l2, hLr, hD, hl2⟩ := List.map_eq_append_iff.mp hsplit
        obtain ⟨S0, r0, rfl, hS0, hr0⟩ := List.map_eq_cons_iff.mp hl2
        have hbS0 : b ∈ S0 := (hmemf S0 b).mp (by rw [hS0]; exact hb)
        have hbflat : b ∈ L.reverse.flatten :=
          List.mem_flatten.mpr ⟨S0, by rw [hLr]; simp, hbS0⟩
        obtain ⟨e, he⟩ := (hvert b).mp hbflat
        have he' := he
        rw [hnc] at he'
        cases ho : Treap.has old b with
        | true => rw [ho] at he'; simp at he'
        | false =>
          rw [ho] at he'
          have heL : Treap.get L'.code b = some e := by simpa using he'
          have hnm : realOf L'.code b = some e.nomm := by simp [realOf, heL]
          refine ⟨scan_wf hB b e.nomm hnm, e.nomm, hnm, annot_noAx0' (hB.codeOK b e.nomm hnm), fun c hc => ?_⟩
          cases hoc : Treap.has old c with
          | true => exact Or.inl (hfl c hoc)
          | false =>
            right
            obtain ⟨mc, hmc⟩ := scan_closed hB b e.nomm hnm c hc
            have hmc' : (Treap.get L'.code c).map (·.nomm) = some mc := hmc
            obtain ⟨ec, hec, -⟩ := Option.map_eq_some_iff.mp hmc'
            have hgc : Treap.get (newCodeOf old L'.code) c = some ec := by rw [hnc, hoc]; simpa using hec
            have hkid : c ∈ kidsOf (newGraph (newCodeOf old L'.code)) b :=
              (mem_kids_new he c).mpr ⟨hcov b e heL c hc, (Treap.has_iff _ _).mpr ⟨ec, hgc⟩⟩
            obtain ⟨X, hX, hcX⟩ := List.mem_flatten.mp ((hvert c).mpr ⟨ec, hgc⟩)
            rw [hLr] at hX
            rcases List.mem_append.mp hX with hX | hX
            · right
              rw [← hD]
              exact (hmapflat l1 c).mpr (List.mem_flatten.mpr ⟨X, hX, hcX⟩)
            · rcases List.mem_cons.mp hX with rfl | hX
              · left
                rw [← hS0]
                exact (hmemf X c).mpr hcX
              · exact absurd hkid (flop_split (tjSpec_flop hspec) hLr hbS0 hX hcX))
    refine ⟨_, Gf, hs, by rw [List.map_map]; exact hG, fun b hb => ?_, fun b hb => ?_⟩
    · refine (hGf b).mpr ?_
      obtain ⟨e, he⟩ := hb
      cases ho : Treap.has old b with
      | true => exact Or.inl (hfl b ho)
      | false =>
        right
        have hg : Treap.get (newCodeOf old L'.code) b = some e := by rw [hnc, ho]; simpa using he
        exact (hmapflat _ b).mpr ((hvert b).mpr ⟨e, hg⟩)
    · rcases (hGf b).mp hb with h | h
      · exact Or.inl h
      · exact Or.inr ((hvert b).mp ((hmapflat _ b).mp h))

/-- **The members of the SCCs of a poke are its new bells.** -/
theorem newSccs_mem {nc : M Bell (VarEntry M)} {sccs : List (M Bell Unit)} (hs : newSccs nc = some sccs)
    (b : Bell) : b ∈ (sccs.map rapKeys).flatten ↔ ∃ e, Treap.get nc b = some e := by
  rcases newSccs_ret nc with ⟨hemp, hs'⟩ | ⟨L, hspec, hs'⟩
  · rw [hs'] at hs
    cases hs
    constructor
    · intro h; simp at h
    · rintro ⟨e, he⟩
      have hm := (Treap.mem_tap _ _ _).mpr he
      rw [List.isEmpty_iff.mp hemp] at hm
      cases hm
  · rw [hs'] at hs
    cases hs
    have hc := hspec.2.1 b
    simp only [List.map_map, List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨_, ⟨S, hS, rfl⟩, hx⟩
      have hbS : b ∈ S := (mem_rap_silt S b).mp hx
      have hpos : 0 < L.flatten.count b :=
        List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨S, List.mem_reverse.mp hS, hbS⟩)
      by_cases hv : b ∈ tjVerts (newGraph nc)
      · exact newGraph_vert hv
      · rw [ite_eq_right hv] at hc; omega
    · rintro ⟨e, he⟩
      rw [ite_eq_left (newGraph_vert_of he)] at hc
      obtain ⟨S, hS, hbS⟩ := List.mem_flatten.mp (List.count_pos_iff.mp (by omega : 0 < L.flatten.count b))
      exact ⟨_, ⟨S, List.mem_reverse.mpr hS, rfl⟩, (mem_rap_silt S b).mpr hbS⟩

end Formalization.SkaModel.Total
