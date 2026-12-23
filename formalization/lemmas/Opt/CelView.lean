import lemmas.Opt.CelCarry

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The cell annotation on the `unproxy` view (track OPT, run one; (CEL), the carry of the last step, second form)

`CelCarry.celAnn_toStraight` asks the annotation of the RAW blocks and the proxy facts `ProxOK`.  Its clause
`ProxOK.cel` (a `%hed` / `%tal` of a key of `cond` is behind a `%cel` of the SAME register in its body) is not what
`+soft-cut` writes: its table `chk` is keyed by the register seen through `cond.gen` (`org`, Hoon line 5749), so a
second request whose register is another proxy of the same source gets no `%cel` of its own.  The guard and the
split are then on two registers that only `unproxy` makes one.  The form that follows the Hoon is stated on the view
of the blocks through `unproxy` (the view of TOT's `midView`):

* `BlocksOKAV V K`: the all-blocks annotation on a lookup of blocks.
* `BlocksOKAV.ren`: an injective renaming of the registers keeps it (no chase).
* **`celAnn_chase`**: the annotation of the blocks renamed with NO chase (`renView bs f`) is a cell annotation of
  `renameBlocks bs f`: the chase only (`chase_back`; a `%clq` whose two ends chase to one block loses its `ClqYes`,
  then the no-end's own edge condition gives `CellOut`).  No condition on `f`.
* `blocksOKAV_start`, `renView_start`: moving the unannotated entry block to `0`.
* **`celAnn_toStraightU`**: `BlocksOKAV (renView blocks (unproxy cond)) K` with nothing annotated at the entry block
  gives a cell annotation of the straight of `+to-straight` (for a need whose registers are no proxies).  No
  `ProxOK`.
* **`staticAnn_toStraightU`**: with the flat poison certificate, the whole `StaticAnn` of the straight.
* `blocksOKAV_guard`: the in-body guard of every block is an annotation with nothing annotated.
* `CelLocal V ent`, `blocksOKAV_local`: the local form (in the body, or every jump into the block is a yes edge of
  a `%clq` of the register) is an annotation with nothing at block `0` and at the entry block.
* `blocksOKAV_front`: ops with no `%hed` / `%tal` put in front of the body of the unannotated entry block keep it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Comp Formalization.SkaModel.Total
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Glue Formalization.SkaModel.Path Formalization.Compiler Formalization.Hoon

section CelView
variable {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map]

/-- **The all-blocks form of the cell annotation on a lookup of blocks.** -/
structure BlocksOKAV (V : Nat → Option Blob) (K : Nat → Nat → Prop) : Prop where
  par : ∀ o b s, V o = some b → K o s → s ∉ b.par
  zero : ∀ s, ¬ K 0 s
  edge : ∀ o b j s, V o = some b → j ∈ getJmps b.fin → K j.there s →
    ClqYes b.fin s j.there ∨ CellOut K o b s
  split : ∀ o b, V o = some b → ∀ i p s, b.body[i]? = some p → splitReg p = some s →
    (∃ j : Nat, j < i ∧ b.body[j]? = some (Pole.cel s) ∧
      ∀ l, j < l → l < i → ∀ q, b.body[l]? = some q → aliasDst q ≠ some s) ∨
    (K o s ∧ NoWriteBefore b.body i s)

theorem blocksOKAV_of {bl : Map Blob} {K : Nat → Nat → Prop} (h : BlocksOKA bl K) : BlocksOKAV (HoonMap.get bl) K :=
  ⟨h.par, h.zero, h.edge, h.split⟩

theorem blocksOKA_ofV {bl : Map Blob} {K : Nat → Nat → Prop} (h : BlocksOKAV (HoonMap.get bl) K) : BlocksOKA bl K :=
  ⟨h.par, h.zero, h.edge, h.split⟩

/-- **The in-body guard of every block is an annotation with nothing annotated.** -/
theorem blocksOKAV_guard {V : Nat → Option Blob}
    (h : ∀ o b, V o = some b → ∀ i p s, b.body[i]? = some p → splitReg p = some s →
      ∃ j : Nat, j < i ∧ b.body[j]? = some (Pole.cel s) ∧
        ∀ l, j < l → l < i → ∀ q, b.body[l]? = some q → aliasDst q ≠ some s) :
    BlocksOKAV V (fun _ _ => False) where
  par := fun _ _ _ _ hk => hk.elim
  zero := fun _ hk => hk
  edge := fun _ _ _ _ _ _ hk => hk.elim
  split := fun o b hb i p s hp hs => Or.inl (h o b hb i p s hp hs)

/-- **The LOCAL form of the cell guard on a lookup of blocks**, entered at `ent`: a `%hed` / `%tal` is behind a
`%cel` of its register in its body with no write between, or its block (not `0`, not the entry block) does not take
the register as a parameter, writes it at no op before, and EVERY jump into the block is the yes edge of a `%clq` of
the register.  No annotation is named: the form in which an emitter's fact is stated. -/
def CelLocal (V : Nat → Option Blob) (ent : Nat) : Prop :=
  ∀ o b i p s, V o = some b → b.body[i]? = some p → splitReg p = some s →
    (∃ j : Nat, j < i ∧ b.body[j]? = some (Pole.cel s) ∧
      ∀ l, j < l → l < i → ∀ q, b.body[l]? = some q → aliasDst q ≠ some s) ∨
    (o ≠ 0 ∧ o ≠ ent ∧ s ∉ b.par ∧ NoWriteBefore b.body i s ∧
      ∀ o' b' j, V o' = some b' → j ∈ getJmps b'.fin → j.there = o → ClqYes b'.fin s o)

/-- **The local form is an all-blocks annotation** with nothing annotated at block `0` and at the entry block. -/
theorem blocksOKAV_local {V : Nat → Option Blob} {ent : Nat} (h : CelLocal V ent) :
    ∃ K, BlocksOKAV V K ∧ ∀ s, ¬ K ent s := by
  refine ⟨fun o s => o ≠ 0 ∧ o ≠ ent ∧ (∀ b, V o = some b → s ∉ b.par) ∧
    ∀ o' b' j, V o' = some b' → j ∈ getJmps b'.fin → j.there = o → ClqYes b'.fin s o, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun o b s hb hk => hk.2.2.1 b hb
  · exact fun s hk => hk.1 rfl
  · exact fun o b j s hb hj hk => Or.inl (hk.2.2.2 o b j hb hj rfl)
  · intro o b hb i p s hp hs
    rcases h o b i p s hb hp hs with h1 | ⟨h0, he, hpar, hw, hy⟩
    · exact Or.inl h1
    · exact Or.inr ⟨⟨h0, he, fun b' hb' => by rw [hb] at hb'; cases hb'; exact hpar, hy⟩, hw⟩
  · exact fun s hk => hk.2.1 rfl

theorem cellOut_body {K : Nat → Nat → Prop} {o : Nat} {b b' : Blob} {s : Nat} (e : b.body = b'.body)
    (h : CellOut K o b s) : CellOut K o b' s := by
  unfold CellOut at h ⊢
  rw [← e]
  exact h

/-- **An injective renaming of the registers keeps the annotation** (no chase). -/
theorem BlocksOKAV.ren {V : Nat → Option Blob} {K : Nat → Nat → Prop} {f : Nat → Nat} (hi : RInj f)
    (h : BlocksOKAV V K) :
    BlocksOKAV (fun k => (V k).map (renBlob f)) (fun l s => ∃ s0, K l s0 ∧ f s0 = s) := by
  have blk : ∀ k b', (V k).map (renBlob f) = some b' → ∃ b, V k = some b ∧ b' = renBlob f b := fun k b' hk => by
    obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.mp hk
    exact ⟨b, hb, e.symm⟩
  have W : ∀ (b : Blob) (s0 : Nat), ∀ q ∈ b.body, ∀ x, aliasDst q = some x → f x = f s0 → x = s0 :=
    fun _ _ _ _ _ _ e => hi _ _ e
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro k b' s hk ⟨s0, hk0, rfl⟩ hm
    obtain ⟨b, hb, rfl⟩ := blk k b' hk
    obtain ⟨p, hp, ep⟩ := List.mem_map.mp (show f s0 ∈ b.par.map f from hm)
    exact h.par k b s0 hb hk0 (by rw [← hi _ _ ep]; exact hp)
  · rintro s ⟨s0, h0, -⟩; exact h.zero s0 h0
  · rintro k b' j' s hk hj ⟨s0, hk0, rfl⟩
    obtain ⟨b, hb, rfl⟩ := blk k b' hk
    have hj1 : j' ∈ (getJmps b.fin).map (renJmp f) := by rw [← getJmps_renFin]; exact hj
    obtain ⟨j, hj0, rfl⟩ := List.mem_map.mp hj1
    rcases h.edge k b j s0 hb hj0 hk0 with ⟨z, w, e, ne⟩ | hc
    · exact Or.inl ⟨renJmp f z, renJmp f w, by show renFin f b.fin = _; rw [e]; rfl, ne⟩
    · exact Or.inr (cellOut_ren (fin := renFin f b.fin) hc (W b s0))
  · intro k b' hk i p' s hp hs
    obtain ⟨b, hb, rfl⟩ := blk k b' hk
    change (b.body.map (renPole f))[i]? = some p' at hp
    rw [List.getElem?_map] at hp
    obtain ⟨p, hp0, rfl⟩ := Option.map_eq_some_iff.mp hp
    rw [splitReg_ren] at hs
    obtain ⟨s0, hs0, rfl⟩ := Option.map_eq_some_iff.mp hs
    rcases h.split k b hb i p s0 hp0 hs0 with ⟨j, hj, hc, hw⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨j, hj, by show (b.body.map (renPole f))[j]? = _; rw [List.getElem?_map, hc]; rfl,
        fun l l1 l2 => noWrite_ren (hw l l1 l2) (W b s0)⟩
    · exact Or.inr ⟨⟨s0, h1, rfl⟩, nwb_ren h2 (W b s0)⟩

/-- **The chase keeps the cell annotation**: the all-blocks annotation of the blocks renamed with no chase is a
cell annotation of the finished blocks.  No condition on the renaming. -/
theorem celAnn_chase {bs new : TM Blob} {K : Nat → Nat → Prop} {f : Nat → Nat} (hB : BlocksOKAV (renView bs f) K)
    (h : renameBlocks bs f = some new) : CelAnn new K := by
  have get : ∀ k b', HoonMap.get new k = some b' → ∃ b fin, HoonMap.get bs k = some b ∧
      chaseFin bs f b.fin = some fin ∧ b' = ⟨b.par.map f, b.body.map (renPole f), fin⟩ := by
    intro k b' hk
    cases hb : HoonMap.get bs k with
    | none => rw [(Total.renameBlocks_get h k).1 hb] at hk; cases hk
    | some b =>
    obtain ⟨kb, hkb, hkn⟩ := (Total.renameBlocks_get h k).2 b hb
    rw [hkn] at hk
    subst hk
    unfold keepBlock at hkb
    split at hkb
    · cases hkb
    obtain ⟨fin, hfin, e⟩ := Option.map_eq_some_iff.mp hkb
    cases e
    exact ⟨b, fin, rfl, hfin, rfl⟩
  have view : ∀ k b, HoonMap.get bs k = some b → renView bs f k = some (renBlob f b) := fun k b hb => by
    simp [renView, hb]
  have back : ∀ s br j j1, chase bs br j = some j1 → K j1.there s → K j.there s := by
    intro s br j j1 hc hk1
    refine chase_back bs br (fun l => K l s) (fun k b t hb hby ht hk => ?_) j j1 hc hk1
    have hm : renJmp f t ∈ getJmps (renBlob f b).fin := by
      show _ ∈ getJmps (renFin f b.fin)
      rw [ht]; simp [renFin, getJmps]
    rcases hB.edge k (renBlob f b) (renJmp f t) s (view k b hb) hm hk with ⟨z, w, e, -⟩ | ⟨h1, -⟩ | ⟨j, hj, -⟩
    · have e' : renFin f b.fin = Termin.clq s z w := e
      rw [ht] at e'
      simp [renFin] at e'
    · exact h1
    · have hj' : j < (b.body.map (renPole f)).length := hj
      rw [bypassable_body hby] at hj'
      simp at hj'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k b' s hk hk0 hm
    obtain ⟨b, fin, hb, hfin, rfl⟩ := get k b' hk
    exact hB.par k (renBlob f b) s (view k b hb) hk0 hm
  · exact hB.zero
  · intro k b' j' s _ hk hj hk0
    obtain ⟨b, fin, hb, hfin, rfl⟩ := get k b' hk
    have hv := view k b hb
    have cout : CellOut K k (renBlob f b) s → CellOut K k ⟨b.par.map f, b.body.map (renPole f), fin⟩ s :=
      cellOut_body rfl
    have orig : ∀ j, j ∈ getJmps b.fin → K j.there s →
        ClqYes (renFin f b.fin) s j.there ∨ CellOut K k (renBlob f b) s := fun j hj hk =>
      hB.edge k (renBlob f b) (renJmp f j) s hv
        (by show _ ∈ getJmps (renFin f b.fin); rw [getJmps_renFin]; exact List.mem_map_of_mem hj) hk
    by_cases hq : ∃ s1 z w, b.fin = Termin.clq s1 z w
    · obtain ⟨s1, z, w, hfb⟩ := hq
      rw [hfb] at hfin orig
      simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hfin
      obtain ⟨z', hz, w', hw, rfl⟩ := hfin
      have hwback : K w'.there s → CellOut K k (renBlob f b) s := fun hk1 => by
        rcases orig w (by simp [getJmps]) (back s true w w' hw hk1) with ⟨z2, w2, e2, ne⟩ | hc
        · simp only [renFin, Termin.clq.injEq] at e2
          obtain ⟨-, -, rfl⟩ := e2
          exact absurd rfl ne
        · exact hc
      simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · rcases orig z (by simp [getJmps]) (back s true z z' hz hk0) with ⟨z2, w2, e2, ne⟩ | hc
        · simp only [renFin, Termin.clq.injEq] at e2
          obtain ⟨rfl, -, -⟩ := e2
          by_cases hzw : w'.there = z'.there
          · exact Or.inr (cout (hwback (by rw [hzw]; exact hk0)))
          · exact Or.inl ⟨renJmp f z', renJmp f w', rfl, hzw⟩
        · exact Or.inr (cout hc)
      · exact Or.inr (cout (hwback hk0))
    · obtain ⟨j, hj0, br, j1, hc, rfl⟩ := chaseFin_jmps hfin j' hj
      rcases orig j hj0 (back s br j j1 hc hk0) with ⟨z2, w2, e2, -⟩ | hc'
      · exfalso
        cases hbf : b.fin with
        | clq s1 z w => exact hq ⟨_, _, _, hbf⟩
        | _ => rw [hbf] at e2; simp [renFin] at e2
      · exact Or.inr (cout hc')
  · intro k b' i p s _ hk hp hs
    obtain ⟨b, fin, hb, hfin, rfl⟩ := get k b' hk
    exact hB.split k (renBlob f b) (view k b hb) i p s hp hs

/-- **Moving the unannotated entry block to `0` keeps the annotation** (on lookups). -/
theorem blocksOKAV_start {V V' : Nat → Option Blob} {K : Nat → Nat → Prop} {o : Nat} (hB : BlocksOKAV V K)
    (ho : ∀ s, ¬ K o s) (hV : ∀ k b, V' k = some b → (k = 0 ∧ V o = some b) ∨ V k = some b) :
    BlocksOKAV V' K where
  par := fun k b s hb hk => by
    rcases hV k b hb with ⟨rfl, -⟩ | hb
    · exact absurd hk (hB.zero s)
    · exact hB.par k b s hb hk
  zero := hB.zero
  edge := fun k b j s hb hj hk => by
    rcases hV k b hb with ⟨rfl, hb0⟩ | hb
    · rcases hB.edge o b j s hb0 hj hk with h | ⟨h1, -⟩ | h
      · exact Or.inl h
      · exact absurd h1 (ho s)
      · exact Or.inr (Or.inr h)
    · exact hB.edge k b j s hb hj hk
  split := fun k b hb i p s hp hs => by
    rcases hV k b hb with ⟨rfl, hb0⟩ | hb
    · rcases hB.split o b hb0 i p s hp hs with h | ⟨h1, -⟩
      · exact Or.inl h
      · exact absurd h1 (ho s)
    · exact hB.split k b hb i p s hp hs

/-- **Ops with no `%hed` / `%tal` put in front of the body of the unannotated entry block keep the annotation.** -/
theorem blocksOKAV_front {V V' : Nat → Option Blob} {K : Nat → Nat → Prop} {o : Nat} (hB : BlocksOKAV V K)
    (ho : ∀ s, ¬ K o s)
    (hV : ∀ k b', V' k = some b' → (k ≠ o ∧ V k = some b') ∨
      (k = o ∧ ∃ b pre, V o = some b ∧ b' = ⟨b.par, pre ++ b.body, b.fin⟩ ∧ ∀ p ∈ pre, splitReg p = Option.none)) :
    BlocksOKAV V' K := by
  have sh : ∀ (pre body : List Pole) (j : Nat), (pre ++ body)[pre.length + j]? = body[j]? := fun pre body j => by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have nw : ∀ (pre body : List Pole) (j n s : Nat),
      (∀ l, j < l → l < n → ∀ q, body[l]? = some q → aliasDst q ≠ some s) →
      ∀ l, pre.length + j < l → l < pre.length + n → ∀ q, (pre ++ body)[l]? = some q → aliasDst q ≠ some s := by
    intro pre body j n s hw l l1 l2 q hq
    have hl : pre.length ≤ l := by omega
    rw [List.getElem?_append_right hl] at hq
    exact hw (l - pre.length) (by omega) (by omega) q hq
  refine ⟨?_, hB.zero, ?_, ?_⟩
  · intro k b' s hk hks
    rcases hV k b' hk with ⟨-, hb⟩ | ⟨rfl, -⟩
    · exact hB.par k b' s hb hks
    · exact absurd hks (ho s)
  · intro k b' j s hk hj hks
    rcases hV k b' hk with ⟨-, hb⟩ | ⟨rfl, b, pre, hb, rfl, -⟩
    · exact hB.edge k b' j s hb hj hks
    · rcases hB.edge k b j s hb hj hks with h | ⟨h1, -⟩ | ⟨i, hi, hc, hw⟩
      · exact Or.inl h
      · exact absurd h1 (ho s)
      · refine Or.inr (Or.inr ⟨pre.length + i, ?_, ?_, ?_⟩)
        · show pre.length + i < (pre ++ b.body).length
          rw [List.length_append]; omega
        · show (pre ++ b.body)[pre.length + i]? = _
          rw [sh]; exact hc
        · intro l l1 l2 q hq
          have l2' : l < pre.length + b.body.length := by
            have : l < (pre ++ b.body).length := l2
            rwa [List.length_append] at this
          exact nw pre b.body i b.body.length s hw l l1 l2' q hq
  · intro k b' hk i p s hp hs
    rcases hV k b' hk with ⟨-, hb⟩ | ⟨rfl, b, pre, hb, rfl, hpre⟩
    · exact hB.split k b' hb i p s hp hs
    · have hp' : (pre ++ b.body)[i]? = some p := hp
      by_cases hi : i < pre.length
      · rw [List.getElem?_append_left hi] at hp'
        rw [hpre p (List.mem_of_getElem? hp')] at hs
        cases hs
      · have hil : pre.length ≤ i := Nat.le_of_not_lt hi
        rw [List.getElem?_append_right hil] at hp'
        rcases hB.split k b hb (i - pre.length) p s hp' hs with ⟨j, hj, hc, hw⟩ | ⟨h1, -⟩
        · refine Or.inl ⟨pre.length + j, by omega, ?_, ?_⟩
          · show (pre ++ b.body)[pre.length + j]? = _
            rw [sh]; exact hc
          · intro l l1 l2 q hq
            exact nw pre b.body j (i - pre.length) s hw l l1 (by omega) q hq
        · exact absurd h1 (ho s)

theorem renView_start {bl : Map Blob} {u : Nat → Nat} {o : Nat} {start : Blob}
    (hst : HoonMap.get bl o = some start) :
    ∀ k b, renView (HoonMap.put (HoonMap.del bl o) 0 start) u k = some b →
      (k = 0 ∧ renView bl u o = some b) ∨ renView bl u k = some b := by
  intro k b hb
  obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
  rcases get_start hb0 with ⟨rfl, rfl⟩ | h
  · exact Or.inl ⟨rfl, by simp [renView, hst]⟩
  · exact Or.inr (by simp [renView, h])

/-- **The renaming path behind `unproxy` carries the cell annotation of the `unproxy` view**: the entry block moved
to `0`, an injective map behind `unproxy`, the chase. -/
theorem celAnn_renU {cond : TM (Nat × List Nat)} {blocks new : TM Blob} {o : Nat} {start : Blob} {ρ : Nat → Nat}
    (hs : HoonMap.get blocks o = some start) (hi : RInj ρ)
    (hr : renameBlocks (HoonMap.put (HoonMap.del blocks o) 0 start) (fun r => ρ (unproxy cond r)) = some new)
    {K : Nat → Nat → Prop} (hB : BlocksOKAV (renView blocks (unproxy cond)) K) (ho : ∀ s, ¬ K o s) :
    ∃ K', CelAnn new K' := by
  have h2 := (blocksOKAV_start hB ho (renView_start (u := unproxy cond) hs)).ren hi
  have e : (fun k => (renView (HoonMap.put (HoonMap.del blocks o) 0 start) (unproxy cond) k).map (renBlob ρ)) =
      renView (HoonMap.put (HoonMap.del blocks o) 0 start) (fun r => ρ (unproxy cond r)) := by
    funext k
    simp only [renView, Option.map_map]
    cases HoonMap.get (HoonMap.put (HoonMap.del blocks o) 0 start) k with
    | none => rfl
    | some b => simp only [Option.map_some, Function.comp, renBlob_comp']
  rw [e] at h2
  exact ⟨_, celAnn_chase h2 hr⟩

/-- **`+to-straight` carries the cell annotation of the `unproxy` view**: for a need whose registers are no
proxies, the all-blocks annotation of the blocks seen through `unproxy`, with nothing annotated at the entry block,
gives a cell annotation of the straight. -/
theorem celAnn_toStraightU {cond : TM (Nat × List Nat)} {blocks : TM Blob} {ned : Need} {o : Nat}
    {str : Straight TM} (hc : ∀ r ∈ flattenNeed ned, HoonMap.get cond r = Option.none)
    (h : toStraightF cond blocks ned o = some str) {K : Nat → Nat → Prop}
    (hB : BlocksOKAV (renView blocks (unproxy cond)) K) (ho : ∀ s, ¬ K o s) : ∃ K', CelAnn str.blocks K' := by
  obtain ⟨start, ρ, hs, hi, -, hr⟩ := toStraightF_specN hc h
  exact celAnn_renU hs hi hr hB ho

/-- **`+to-straight` gives the whole static annotation** of its straight from facts of the state in front: the flat
poison certificate over a set `Z` that `unproxy` respects, and the all-blocks cell annotation of the `unproxy` view
with nothing at the entry block. -/
theorem staticAnn_toStraightU {cond : TM (Nat × List Nat)} {blocks : TM Blob} {ned : Need} {o : Nat}
    {str : Straight TM} (hc : ∀ r ∈ flattenNeed ned, HoonMap.get cond r = Option.none)
    (h : toStraightF cond blocks ned o = some str) {start : Blob} (hs : HoonMap.get blocks o = some start)
    {Z : Nat → Prop} (hu : ∀ r r', unproxy cond r = unproxy cond r' → Z r → Z r')
    (hZ : PoisFlatV (HoonMap.get (HoonMap.put (HoonMap.del blocks o) 0 start)) Z)
    {K : Nat → Nat → Prop} (hB : BlocksOKAV (renView blocks (unproxy cond)) K) (ho : ∀ s, ¬ K o s) :
    StaticAnn str :=
  ⟨poisAnn_toStraight_flat hc h hs hu hZ, celAnn_toStraightU hc h hB ho⟩

end CelView

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.blocksOKAV_local
#check @Formalization.SkaModel.Opt.celAnn_chase
#check @Formalization.SkaModel.Opt.celAnn_renU
#check @Formalization.SkaModel.Opt.celAnn_toStraightU
#check @Formalization.SkaModel.Opt.staticAnn_toStraightU
#print axioms Formalization.SkaModel.Opt.blocksOKAV_local
#print axioms Formalization.SkaModel.Opt.blocksOKAV_front
#print axioms Formalization.SkaModel.Opt.celAnn_chase
#print axioms Formalization.SkaModel.Opt.celAnn_toStraightU
#print axioms Formalization.SkaModel.Opt.staticAnn_toStraightU
