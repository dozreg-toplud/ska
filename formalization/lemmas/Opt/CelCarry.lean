import lemmas.Opt.StraightCarry

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The cell annotation through `+to-straight` (track OPT, run one; (CEL), the carry of the last step)

`StaticAnn` (`EntryStatic.lean`) asks a cell annotation (`Glue.CelAnn`) of every entry of the two caches: every
`%hed s` / `%tal s` of a block comes after a `%cel s` of the same body, or the block is entered only with a cell in
`s`.  An entry is a straight of `+to-straight`.  This file is the carry through that last step, ported from the old
tree (`lemmas/Glue/StraightRen.lean`, `GuardCalls.lean`, `GuardFinal.lean`, which do not build on the present
model) onto the present `renameBlocks` (`Total.renameBlocks_get`, `Total.toStraightF_specN`).

* `BlocksOKA bl K`: the all-blocks form of the annotation (no reachability), the form the carries are stated on;
  `celAnn_of_blocksOKA`.
* `chase_back`: what `+chase` lands on carries the annotation back to the jump it started from (a bypassed block
  is an empty hop: its edge condition is the annotation itself, `ann_back`).
* `Want`, `RenA`: the renaming condition.  For every register whose guard matters in a block (annotated there,
  split there or tested by `%cel` there), the renaming sends no OTHER register the block writes or takes as a
  parameter onto it.  The renaming need not be injective (`unproxy` is not).
* **`celAnn_rename`**: `BlocksOKA bs K` and `RenA bs K f` give `CelAnn` of the renamed blocks with the renamed
  annotation.  A `%clq` whose two ends chase to one block loses its `ClqYes`; then the no-end's own edge condition
  gives `CellOut`.
* `blocksOKA_start`: moving the unannotated entry block to `0`.
* `ProxOK bl cond`: the three proxy facts of a state, none naming the annotation: no written register or parameter
  is a key of `cond` (`wr`), a split of a key comes after a `%cel` of it (`cel`), and a block that splits or tests a
  key does not write or take its source (`src`).  `blocksOKA_np`: the annotation restricted to registers that are
  no keys; `renA_prox`: `ProxOK` gives `RenA` for an injective map behind `unproxy`.
* **`celAnn_toStraight`**: `BlocksOKA blocks K` with no annotation at the entry block, and `ProxOK blocks cond`,
  give a cell annotation of the straight of `+to-straight` (for a need whose registers are no proxies).
* **`staticAnn_toStraight`**: with the flat poison certificate (`poisAnn_toStraight_flat`), the whole `StaticAnn`
  of the straight from facts of the state in front of `+to-straight`.

What is NOT here: `BlocksOKA` and `ProxOK` of the state in front of `+to-straight` (the carries backwards through
the member finish and the walk; `GapOpt.CelPrem` is still the named premise).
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

section CelCarry
variable {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map]

/-! ## The all-blocks form -/

/-- **The all-blocks form of the cell annotation** (no reachability). -/
structure BlocksOKA (bl : Map Blob) (K : Nat → Nat → Prop) : Prop where
  par : ∀ o b s, HoonMap.get bl o = some b → K o s → s ∉ b.par
  zero : ∀ s, ¬ K 0 s
  edge : ∀ o b j s, HoonMap.get bl o = some b → j ∈ getJmps b.fin → K j.there s →
    ClqYes b.fin s j.there ∨ CellOut K o b s
  split : ∀ o b, HoonMap.get bl o = some b → ∀ i p s, b.body[i]? = some p → splitReg p = some s →
    (∃ j : Nat, j < i ∧ b.body[j]? = some (Pole.cel s) ∧
      ∀ l, j < l → l < i → ∀ q, b.body[l]? = some q → aliasDst q ≠ some s) ∨
    (K o s ∧ NoWriteBefore b.body i s)

theorem celAnn_of_blocksOKA {bl : Map Blob} {K : Nat → Nat → Prop} (h : BlocksOKA bl K) : CelAnn bl K where
  par := h.par
  zero := h.zero
  edge := fun o b j s _ hb hj hk => h.edge o b j s hb hj hk
  split := fun o b i p s _ hb hp hs => h.split o b hb i p s hp hs

/-! ## `+chase`, backward -/

open Lean.Order in
/-- **A property of the target of a chase holds of the jump it started
from**, if every bypassed block passes it back from its hop. -/
theorem chase_back (bs : Map Blob) (br : Bool) (Q : Nat → Prop)
    (h : ∀ k b t, HoonMap.get bs k = some b → bypassable br b = true → b.fin = Termin.hop t → Q t.there → Q k) :
    ∀ j j', chase bs br j = some j' → Q j'.there → Q j.there := by
  refine chase.fixpoint_induct bs br (fun f => ∀ j j', f j = some j' → Q j'.there → Q j.there) ?_ ?_
  · exact admissible_pi_apply _ (fun j => admissible_pi _ (fun j' => Option.admissible_eq_some _ j'))
  · intro f ih j j' hf hj
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
    obtain ⟨b, hb, hf⟩ := hf
    split at hf
    · rename_i t ht
      split at hf
      · rename_i hby
        split at hf
        · exact h _ _ _ hb hby ht (ih t j' hf hj)
        · cases hf
      · cases hf; exact hj
    · cases hf; exact hj

/-- **An empty hop passes the annotation back.** -/
theorem ann_back {bs : Map Blob} {K : Nat → Nat → Prop} (hB : BlocksOKA bs K) (br : Bool) (s0 : Nat) :
    ∀ k b t, HoonMap.get bs k = some b → bypassable br b = true → b.fin = Termin.hop t → K t.there s0 →
      K k s0 := by
  intro k b t hb hby ht hk
  rcases hB.edge k b t s0 hb (by rw [ht]; simp [getJmps]) hk with ⟨z, w, e, -⟩ | ⟨h1, -⟩ | ⟨j, hj, -⟩
  · rw [ht] at e; cases e
  · exact h1
  · rw [bypassable_body hby] at hj; simp at hj

/-- The jumps of a chased end are chased jumps of the end, renamed. -/
theorem chaseFin_jmps {bs : Map Blob} {f : Nat → Nat} {fin fin' : Termin} (hc : chaseFin bs f fin = some fin') :
    ∀ j'' ∈ getJmps fin', ∃ j ∈ getJmps fin, ∃ br j', chase bs br j = some j' ∧ j'' = renJmp f j' := by
  intro j'' hm
  cases fin with
  | clq s z o' =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨z', hz, o'', ho, rfl⟩ := hc
    simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨z, by simp [getJmps], _, z', hz, rfl⟩
    · exact ⟨o', by simp [getJmps], _, o'', ho, rfl⟩
  | eqq l q z o' =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨z', hz, o'', ho, rfl⟩ := hc
    simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨z, by simp [getJmps], _, z', hz, rfl⟩
    · exact ⟨o', by simp [getJmps], _, o'', ho, rfl⟩
  | brn s z o' =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨z', hz, o'', ho, rfl⟩ := hc
    simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨z, by simp [getJmps], _, z', hz, rfl⟩
    · exact ⟨o', by simp [getJmps], _, o'', ho, rfl⟩
  | brz s z o' =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨z', hz, o'', ho, rfl⟩ := hc
    simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨z, by simp [getJmps], _, z', hz, rfl⟩
    · exact ⟨o', by simp [getJmps], _, o'', ho, rfl⟩
  | hop t =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨t', ht, rfl⟩ := hc
    simp only [getJmps, List.mem_singleton] at hm
    subst hm
    exact ⟨t, by simp [getJmps], _, t', ht, rfl⟩
  | lti _ _ _ _ => simp [chaseFin] at hc
  | bom x =>
    cases x with
    | none => simp only [chaseFin, Option.some.injEq] at hc; subst hc; simp [getJmps] at hm
    | some x =>
      simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
      obtain ⟨_, _, rfl⟩ := hc; simp [getJmps] at hm
  | jmp a v => simp only [chaseFin, Option.some.injEq] at hc; subst hc; simp [getJmps] at hm
  | jmf a v n => simp only [chaseFin, Option.some.injEq] at hc; subst hc; simp [getJmps] at hm
  | jsp a s => simp only [chaseFin, Option.some.injEq] at hc; subst hc; simp [getJmps] at hm
  | jsf a s n => simp only [chaseFin, Option.some.injEq] at hc; subst hc; simp [getJmps] at hm
  | don s => simp only [chaseFin, Option.some.injEq] at hc; subst hc; simp [getJmps] at hm

theorem splitReg_ren (f : Nat → Nat) (p : Pole) : splitReg (renPole f p) = (splitReg p).map f := by
  cases p <;> rfl

/-! ## Renaming a block -/

/-- The registers whose guard matters in block `b` at `k`. -/
def Want (K : Nat → Nat → Prop) (k : Nat) (b : Blob) (s : Nat) : Prop :=
  K k s ∨ (∃ p ∈ b.body, splitReg p = some s) ∨ Pole.cel s ∈ b.body

/-- **The renaming condition**: `f` sends no other register a block writes
or takes as a parameter onto a register whose guard matters there. -/
def RenA (bs : Map Blob) (K : Nat → Nat → Prop) (f : Nat → Nat) : Prop :=
  ∀ k b, HoonMap.get bs k = some b → ∀ s, Want K k b s →
    (∀ q ∈ b.body, ∀ x, aliasDst q = some x → f x = f s → x = s) ∧ (∀ p ∈ b.par, f p = f s → p = s)

theorem noWrite_ren {f : Nat → Nat} {body : List Pole} {s l : Nat}
    (hw : ∀ q, body[l]? = some q → aliasDst q ≠ some s)
    (hf : ∀ q ∈ body, ∀ x, aliasDst q = some x → f x = f s → x = s) :
    ∀ q, (body.map (renPole f))[l]? = some q → aliasDst q ≠ some (f s) := by
  intro q' hq
  rw [List.getElem?_map] at hq
  obtain ⟨q, hq0, rfl⟩ := Option.map_eq_some_iff.mp hq
  rw [aliasDst_ren]
  intro e
  obtain ⟨x, hx, ex⟩ := Option.map_eq_some_iff.mp e
  exact hw q hq0 (by rw [hx, hf q (List.mem_of_getElem? hq0) x hx ex])

theorem nwb_ren {f : Nat → Nat} {body : List Pole} {i s : Nat} (hw : NoWriteBefore body i s)
    (hf : ∀ q ∈ body, ∀ x, aliasDst q = some x → f x = f s → x = s) :
    NoWriteBefore (body.map (renPole f)) i (f s) :=
  fun l hl => noWrite_ren (hw l hl) hf

theorem want_of_cellOut {K : Nat → Nat → Prop} {k : Nat} {b : Blob} {s : Nat} (h : CellOut K k b s) :
    Want K k b s := by
  rcases h with ⟨h1, -⟩ | ⟨j, -, hc, -⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inr (List.mem_of_getElem? hc))

theorem cellOut_ren {K : Nat → Nat → Prop} {f : Nat → Nat} {k : Nat} {b : Blob} {fin : Termin} {s : Nat}
    (h : CellOut K k b s) (hf : ∀ q ∈ b.body, ∀ x, aliasDst q = some x → f x = f s → x = s) :
    CellOut (fun l s' => ∃ s0, K l s0 ∧ f s0 = s') k ⟨b.par.map f, b.body.map (renPole f), fin⟩ (f s) := by
  rcases h with ⟨h1, h2⟩ | ⟨j, hj, hc, hw⟩
  · refine Or.inl ⟨⟨s, h1, rfl⟩, ?_⟩
    show NoWriteBefore (b.body.map (renPole f)) (b.body.map (renPole f)).length (f s)
    rw [List.length_map]; exact nwb_ren h2 hf
  · refine Or.inr ⟨j, by simpa using hj, by show (b.body.map (renPole f))[j]? = _; rw [List.getElem?_map, hc]; rfl,
      fun l h1 h2 => noWrite_ren (hw l h1 (by simpa using h2)) hf⟩

/-- **The renaming path keeps the cell annotation**, renamed with the
registers. -/
theorem celAnn_rename {bs new : TM Blob} {K : Nat → Nat → Prop} {f : Nat → Nat} (hB : BlocksOKA bs K)
    (hf : RenA bs K f) (h : renameBlocks bs f = some new) :
    CelAnn new (fun l s => ∃ s0, K l s0 ∧ f s0 = s) := by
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
  have back : ∀ s0 br j j1, chase bs br j = some j1 → K j1.there s0 → K j.there s0 :=
    fun s0 br j j1 hc hk1 => chase_back bs br (fun l => K l s0) (ann_back hB br s0) j j1 hc hk1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro k b' s hk ⟨s0, hk0, rfl⟩ hm
    obtain ⟨b, fin, hb, hfin, rfl⟩ := get k b' hk
    obtain ⟨p, hp, ep⟩ := List.mem_map.mp hm
    exact hB.par k b s0 hb hk0 (by rw [← (hf k b hb s0 (Or.inl hk0)).2 p hp ep]; exact hp)
  · rintro s ⟨s0, h0, -⟩; exact hB.zero s0 h0
  · rintro k b' j' s _ hk hj ⟨s0, hk0, rfl⟩
    obtain ⟨b, fin, hb, hfin, rfl⟩ := get k b' hk
    have W : CellOut K k b s0 → ∀ q ∈ b.body, ∀ x, aliasDst q = some x → f x = f s0 → x = s0 :=
      fun hc => (hf k b hb s0 (want_of_cellOut hc)).1
    by_cases hq : ∃ s1 z w, b.fin = Termin.clq s1 z w
    · obtain ⟨s1, z, w, hfb⟩ := hq
      have orig := fun j hj hk => hB.edge k b j s0 hb hj hk
      rw [hfb] at hfin orig
      simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hfin
      obtain ⟨z', hz, w', hw, rfl⟩ := hfin
      have hwback : K w'.there s0 → CellOut K k b s0 := fun hk1 => by
        rcases orig w (by simp [getJmps]) (back s0 true w w' hw hk1) with ⟨z2, w2, e2, ne⟩ | hc
        · cases e2; exact absurd rfl ne
        · exact hc
      simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · rcases orig z (by simp [getJmps]) (back s0 true z z' hz hk0) with ⟨z2, w2, e2, ne⟩ | hc
        · cases e2
          by_cases hzw : w'.there = z'.there
          · have hc := hwback (by rw [hzw]; exact hk0)
            exact Or.inr (cellOut_ren hc (W hc))
          · exact Or.inl ⟨renJmp f z', renJmp f w', rfl, hzw⟩
        · exact Or.inr (cellOut_ren hc (W hc))
      · have hc := hwback hk0
        exact Or.inr (cellOut_ren hc (W hc))
    · obtain ⟨j, hj0, br, j1, hc, rfl⟩ := chaseFin_jmps hfin j' hj
      rcases hB.edge k b j s0 hb hj0 (back s0 br j j1 hc hk0) with ⟨z2, w2, e2, -⟩ | hc'
      · exact absurd ⟨_, _, _, e2⟩ hq
      · exact Or.inr (cellOut_ren hc' (W hc'))
  · intro k b' i p' s _ hk hp hs
    obtain ⟨b, fin, hb, hfin, rfl⟩ := get k b' hk
    change (b.body.map (renPole f))[i]? = some p' at hp
    rw [List.getElem?_map] at hp
    obtain ⟨p, hp0, rfl⟩ := Option.map_eq_some_iff.mp hp
    rw [splitReg_ren] at hs
    obtain ⟨s0, hs0, rfl⟩ := Option.map_eq_some_iff.mp hs
    have W := (hf k b hb s0 (Or.inr (Or.inl ⟨p, List.mem_of_getElem? hp0, hs0⟩))).1
    rcases hB.split k b hb i p s0 hp0 hs0 with ⟨j, hj, hc, hw⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨j, hj, by show (b.body.map (renPole f))[j]? = _; rw [List.getElem?_map, hc]; rfl,
        fun l l1 l2 => noWrite_ren (hw l l1 l2) W⟩
    · exact Or.inr ⟨⟨s0, h1, rfl⟩, nwb_ren h2 W⟩

/-! ## The start block -/

theorem get_start {bl : Map Blob} {o : Nat} {start : Blob} {k : Nat} {b : Blob}
    (hb : HoonMap.get (HoonMap.put (HoonMap.del bl o) 0 start) k = some b) :
    (k = 0 ∧ b = start) ∨ HoonMap.get bl k = some b := by
  rw [HoonMap.get_put] at hb
  split at hb
  · rename_i e; cases hb; exact Or.inl ⟨e, rfl⟩
  · rw [HoonMap.get_del] at hb
    split at hb
    · cases hb
    · exact Or.inr hb

/-- **Moving the unannotated start block to `0` keeps `BlocksOKA`.** -/
theorem blocksOKA_start {bl : Map Blob} {K : Nat → Nat → Prop} {o : Nat} {start : Blob} (hB : BlocksOKA bl K)
    (ho : ∀ s, ¬ K o s) (hst : HoonMap.get bl o = some start) :
    BlocksOKA (HoonMap.put (HoonMap.del bl o) 0 start) K where
  par := fun k b s hb hk => by
    rcases get_start hb with ⟨rfl, -⟩ | hb
    · exact absurd hk (hB.zero s)
    · exact hB.par k b s hb hk
  zero := hB.zero
  edge := fun k b j s hb hj hk => by
    rcases get_start hb with ⟨rfl, rfl⟩ | hb
    · rcases hB.edge o _ j s hst hj hk with h | ⟨h1, -⟩ | h
      · exact Or.inl h
      · exact absurd h1 (ho s)
      · exact Or.inr (Or.inr h)
    · exact hB.edge k b j s hb hj hk
  split := fun k b hb i p s hp hs => by
    rcases get_start hb with ⟨rfl, rfl⟩ | hb
    · rcases hB.split o _ hst i p s hp hs with h | ⟨h1, -⟩
      · exact Or.inl h
      · exact absurd h1 (ho s)
    · exact hB.split k b hb i p s hp hs

/-! ## The proxy facts -/

/-- **The proxy facts of a state** (no annotation named). -/
structure ProxOK (bl : Map Blob) (cond : Map (Nat × List Nat)) : Prop where
  wr : ∀ k b, HoonMap.get bl k = some b → ∀ x, (x ∈ b.par ∨ ∃ q ∈ b.body, aliasDst q = some x) →
    HoonMap.get cond x = Option.none
  cel : ∀ k b, HoonMap.get bl k = some b → ∀ (i : Nat) (p : Pole) (s : Nat), b.body[i]? = some p → splitReg p = some s →
    HoonMap.get cond s ≠ Option.none → ∃ j : Nat, j < i ∧ b.body[j]? = some (Pole.cel s)
  src : ∀ k b, HoonMap.get bl k = some b → ∀ s v, HoonMap.get cond s = some v →
    ((∃ p ∈ b.body, splitReg p = some s) ∨ Pole.cel s ∈ b.body) →
    v.1 ∉ b.par ∧ ∀ q ∈ b.body, aliasDst q ≠ some v.1

theorem proxOK_start {bl : Map Blob} {cond : Map (Nat × List Nat)} {o : Nat} {start : Blob} (hP : ProxOK bl cond)
    (hst : HoonMap.get bl o = some start) : ProxOK (HoonMap.put (HoonMap.del bl o) 0 start) cond where
  wr := fun k b hb => by
    rcases get_start hb with ⟨-, rfl⟩ | hb
    · exact hP.wr o _ hst
    · exact hP.wr k b hb
  cel := fun k b hb => by
    rcases get_start hb with ⟨-, rfl⟩ | hb
    · exact hP.cel o _ hst
    · exact hP.cel k b hb
  src := fun k b hb => by
    rcases get_start hb with ⟨-, rfl⟩ | hb
    · exact hP.src o _ hst
    · exact hP.src k b hb

/-- **The annotation restricted to registers that are no keys of `cond`.** -/
theorem blocksOKA_np {bl : Map Blob} {cond : Map (Nat × List Nat)} {K : Nat → Nat → Prop} (hB : BlocksOKA bl K)
    (hP : ProxOK bl cond) : BlocksOKA bl (fun l s => K l s ∧ HoonMap.get cond s = Option.none) where
  par := fun o b s hb hk => hB.par o b s hb hk.1
  zero := fun s hk => hB.zero s hk.1
  edge := fun o b j s hb hj hk => by
    rcases hB.edge o b j s hb hj hk.1 with h | ⟨h1, h2⟩ | h3
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨⟨h1, hk.2⟩, h2⟩)
    · exact Or.inr (Or.inr h3)
  split := fun o b hb i p s hp hs => by
    by_cases hc : HoonMap.get cond s = Option.none
    · rcases hB.split o b hb i p s hp hs with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨⟨h1, hc⟩, h2⟩
    · obtain ⟨j, hj, hcj⟩ := hP.cel o b hb i p s hp hs hc
      refine Or.inl ⟨j, hj, hcj, fun l _ _ q hq e => hc ?_⟩
      exact hP.wr o b hb s (Or.inr ⟨q, List.mem_of_getElem? hq, e⟩)

theorem unproxy_self {cond : Map (Nat × List Nat)} {x : Nat} (h : HoonMap.get cond x = Option.none) :
    unproxy cond x = x := by
  simp [unproxy, h]

/-- **`ProxOK` gives the renaming condition for an injective map behind `unproxy`.** -/
theorem renA_prox {bl : Map Blob} {cond : Map (Nat × List Nat)} {K : Nat → Nat → Prop} (hP : ProxOK bl cond)
    {ρ : Nat → Nat} (hi : RInj ρ) :
    RenA bl (fun l s => K l s ∧ HoonMap.get cond s = Option.none) (fun r => ρ (unproxy cond r)) := by
  have key : ∀ k b, HoonMap.get bl k = some b → ∀ s x, Want (fun l s => K l s ∧ HoonMap.get cond s = Option.none) k b s →
      (x ∈ b.par ∨ ∃ q ∈ b.body, aliasDst q = some x) →
      ρ (unproxy cond x) = ρ (unproxy cond s) → x = s := by
    intro k b hb s x hW hx e
    have ex := hi _ _ e
    have hxn := hP.wr k b hb x hx
    rw [unproxy_self hxn] at ex
    cases hs : HoonMap.get cond s with
    | none => rw [unproxy_self hs] at ex; exact ex
    | some v =>
      have hu : unproxy cond s = v.1 := by simp [unproxy, hs]
      rw [hu] at ex
      subst ex
      exfalso
      rcases hW with ⟨-, hn⟩ | hW
      · rw [hs] at hn; cases hn
      · obtain ⟨h1, h2⟩ := hP.src k b hb s v hs hW
        rcases hx with hx | ⟨q, hq, hq'⟩
        · exact h1 hx
        · exact h2 q hq hq'
  intro k b hb s hW
  exact ⟨fun q hq x hx e => key k b hb s x hW (Or.inr ⟨q, hq, hx⟩) e,
    fun p hp e => key k b hb s p hW (Or.inl hp) e⟩

/-! ## `+to-straight` -/

/-- **`+to-straight` carries the cell annotation**: for a need whose registers are no proxies, the all-blocks
annotation of the state in front (nothing annotated at the entry block) and the proxy facts give a cell annotation
of the straight. -/
theorem celAnn_toStraight {cond : TM (Nat × List Nat)} {blocks : TM Blob} {ned : Need} {o : Nat} {str : Straight TM}
    (hc : ∀ r ∈ flattenNeed ned, HoonMap.get cond r = Option.none)
    (h : toStraightF cond blocks ned o = some str) {K : Nat → Nat → Prop} (hB : BlocksOKA blocks K)
    (ho : ∀ s, ¬ K o s) (hP : ProxOK blocks cond) : ∃ K', CelAnn str.blocks K' := by
  obtain ⟨start, ρ, hs, hi, -, hr⟩ := toStraightF_specN hc h
  have hB1 := blocksOKA_np (blocksOKA_start hB ho hs) (proxOK_start hP hs)
  exact ⟨_, celAnn_rename hB1 (renA_prox (proxOK_start hP hs) hi) hr⟩

/-- **`+to-straight` gives the whole static annotation** of its straight from facts of the state in front: the flat
poison certificate over a set `Z` that `unproxy` respects, the all-blocks cell annotation with nothing at the entry
block, and the proxy facts. -/
theorem staticAnn_toStraight {cond : TM (Nat × List Nat)} {blocks : TM Blob} {ned : Need} {o : Nat}
    {str : Straight TM} (hc : ∀ r ∈ flattenNeed ned, HoonMap.get cond r = Option.none)
    (h : toStraightF cond blocks ned o = some str) {start : Blob} (hs : HoonMap.get blocks o = some start)
    {Z : Nat → Prop} (hu : ∀ r r', unproxy cond r = unproxy cond r' → Z r → Z r')
    (hZ : PoisFlatV (HoonMap.get (HoonMap.put (HoonMap.del blocks o) 0 start)) Z)
    {K : Nat → Nat → Prop} (hB : BlocksOKA blocks K) (ho : ∀ s, ¬ K o s) (hP : ProxOK blocks cond) :
    StaticAnn str :=
  ⟨poisAnn_toStraight_flat hc h hs hu hZ, celAnn_toStraight hc h hB ho hP⟩

end CelCarry

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.celAnn_rename
#check @Formalization.SkaModel.Opt.celAnn_toStraight
#check @Formalization.SkaModel.Opt.staticAnn_toStraight
#print axioms Formalization.SkaModel.Opt.celAnn_rename
#print axioms Formalization.SkaModel.Opt.celAnn_toStraight
#print axioms Formalization.SkaModel.Opt.staticAnn_toStraight
