import lemmas.Ska.OptGated
import lemmas.Ska.OptAliasSSADead
import lemmas.Ska.OptAliasInv
import lemmas.Ska.OptHopsBlocks
import lemmas.Ska.OptTopoOK
import lemmas.Ska.OptAliasPlain

/-!
# A fact of the fold lies below the definition of its register (track O20)

The fold of `+alias` (`Opt.foldRun`, track O10) gives a block's end facts from the facts of its live
predecessors (the meet), the refinement after ONE predecessor's undecided test, its parameters and
its ops.  **`fold_fact_path`**: under `DefFirst` and `DefOnceR` (and `Acyclic`, for the order), when
the end facts of a live block `o` have a fact on a register `r` whose definition sits at a reachable
block `J`, every LIVE path of the fold from `0` to `o` (**`LPath`**: along the jumps the fold keeps
feasible, through live blocks) passes `J`.  This is the first lemma of track O17's plan (section 7)
for comparing the fold with the walk of `+alias`.

The proof is an invariant of the fold's `foldl` over its order (`foldPre_below`): every live block
before the current one has the property, on paths through blocks already walked.  A new block's fact
comes (`foldBlock_facts`) from the meet (every live predecessor had it: the path's last predecessor
is one of them), from the refinement of a register its one predecessor's end reads, from a parameter,
or from an op (a destination, or the register of a `%lob`, which the op reads); `DefFirst` gives a
definition of a read register on the path or in the block, and `DefOnceR` makes it `J`.
-/

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedSectionVars false

/-- **A live path of the fold** whose end facts are `E`, the last block first: from `0`, each step
along a jump the fold keeps feasible (`Fold.liveJmps`) out of a live block. -/
inductive LPath (bl : Map Blob) (E : Map Fold.Facts) : List Nat → Prop
  | start : LPath bl E [0]
  | step {p : List Nat} {o : Nat} {b : Blob} {F : Fold.Facts} {j : Jmp} :
      LPath bl E (o :: p) → HoonMap.get E o = some F → HoonMap.get bl o = some b →
      j ∈ Fold.liveJmps F b.fin → LPath bl E (j.there :: o :: p)

namespace Fold

theorem look_isSome_iff (F : Facts) (x : Nat) : (look F x).isSome ↔ ∃ w, (x, w) ∈ F := by
  unfold look
  induction F with
  | nil => simp [List.lookup]
  | cons a l ih =>
    obtain ⟨k, v⟩ := a
    by_cases h : x = k
    · subst h; simp [List.lookup]
    · have hb : (x == k) = false := by simpa using h
      simp only [List.lookup, hb, ih, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ⟨w, hw⟩; exact ⟨w, Or.inr hw⟩
      · rintro ⟨w, hw | hw⟩
        · exact absurd hw.1 h
        · exact ⟨w, hw⟩

theorem look_setF {F : Facts} {r v x : Nat} (h : (look (setF F r v) x).isSome) :
    x = r ∨ (look F x).isSome := by
  rw [look_isSome_iff] at h ⊢
  obtain ⟨w, hw⟩ := h
  unfold setF eraseF at hw
  rcases List.mem_cons.1 hw with e | hw
  · exact Or.inl (Prod.mk.inj e).1
  · exact Or.inr ⟨w, (List.mem_filter.1 hw).1⟩

theorem look_eraseF {F : Facts} {r x : Nat} (h : (look (eraseF F r) x).isSome) : (look F x).isSome := by
  rw [look_isSome_iff] at h ⊢
  obtain ⟨w, hw⟩ := h
  exact ⟨w, (List.mem_filter.1 hw).1⟩

theorem look_meet {A B : Facts} {x : Nat} (h : (look (meet A B) x).isSome) :
    (look A x).isSome ∧ (look B x).isSome := by
  rw [look_isSome_iff] at h
  obtain ⟨w, hw⟩ := h
  unfold meet at hw
  obtain ⟨⟨r, v⟩, hm, he⟩ := List.mem_filterMap.1 hw
  dsimp only at he
  cases hB : look B r with
  | none => rw [hB] at he; cases he
  | some w' =>
    rw [hB] at he
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact ⟨(look_isSome_iff _ _).2 ⟨v, hm⟩, by rw [hB]; rfl⟩

theorem look_foldl_meet {E : Map Facts} {x : Nat} : ∀ (qs : List Nat) (F0 : Facts),
    (look (qs.foldl (fun F q' => meet F (endOf E q')) F0) x).isSome →
      (look F0 x).isSome ∧ ∀ q ∈ qs, (look (endOf E q) x).isSome
  | [], _, h => ⟨h, fun _ h => absurd h List.not_mem_nil⟩
  | q :: qs, F0, h => by
    obtain ⟨h1, h2⟩ := look_foldl_meet qs _ h
    obtain ⟨h3, h4⟩ := look_meet h1
    refine ⟨h3, fun q' hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h4
    · exact h2 q' hq

theorem look_setF_or {F : Facts} {r v x : Nat} {S : List Nat} (hr : r ∈ S)
    (h : (look (setF F r v) x).isSome) : (look F x).isSome ∨ x ∈ S := by
  rcases look_setF h with rfl | h
  · exact Or.inr hr
  · exact Or.inl h

theorem look_refine {o : Nat} {E : Facts} {f : Termin} {F : Facts} {x : Nat}
    (h : (look (refine o E f F) x).isSome) : (look F x).isSome ∨ x ∈ finRegs f := by
  unfold refine at h
  by_cases hd : decided E f = true
  · rw [if_pos hd] at h; exact Or.inl h
  · rw [if_neg hd] at h
    cases f with
    | brn s z o' =>
      have hs : s ∈ finRegs (Termin.brn s z o') := List.mem_cons_self
      dsimp only at h
      split at h
      · exact look_setF_or hs h
      · split at h
        · exact look_setF_or hs h
        · split at h
          · exact look_setF_or hs h
          · exact Or.inl h
    | brz s z o' =>
      have hs : s ∈ finRegs (Termin.brz s z o') := List.mem_cons_self
      dsimp only at h
      split at h
      · exact look_setF_or hs h
      · split at h
        · split at h
          · exact look_setF_or hs h
          · exact Or.inl h
        · exact Or.inl h
    | _ => exact Or.inl h

theorem look_opF {F : Facts} {op : Pole} {x : Nat} (h : (look (opF F op) x).isSome) :
    (look F x).isSome ∨ aliasDst op = some x ∨ op = Pole.lob x := by
  unfold opF at h
  split at h
  · split at h
    · rcases look_setF h with rfl | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h
    · exact Or.inl (look_eraseF h)
  · split at h
    · exact Or.inl h
    · rcases look_setF h with rfl | h
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl h
  · rcases look_setF h with rfl | h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl h
  · rcases look_setF h with rfl | h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl h
  · split at h
    · exact Or.inl (look_eraseF h)
    · exact Or.inl h

theorem look_body {x : Nat} : ∀ (l : List Pole) (F : Facts), (look (l.foldl opF F) x).isSome →
    (look F x).isSome ∨ ∃ (i : Nat) (op : Pole), l[i]? = some op ∧ (aliasDst op = some x ∨ op = Pole.lob x)
  | [], _, h => Or.inl h
  | op :: l, F, h => by
    rcases look_body l _ h with h | ⟨i, op', hi, ho⟩
    · rcases look_opF h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨0, op, rfl, h⟩
    · exact Or.inr ⟨i + 1, op', by simpa using hi, ho⟩

theorem look_foldl_par {x : Nat} {g : Facts → Nat × Nat → Facts}
    (hg : ∀ F pk, (look (g F pk) x).isSome → (look F x).isSome ∨ x = pk.1) :
    ∀ (l : List (Nat × Nat)) (F : Facts), (look (l.foldl g F) x).isSome →
      (look F x).isSome ∨ ∃ pk ∈ l, x = pk.1
  | [], _, h => Or.inl h
  | pk :: l, F, h => by
    rcases look_foldl_par hg l _ h with h | ⟨pk', hm, he⟩
    · rcases hg F pk h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨pk, List.mem_cons_self, h⟩
    · exact Or.inr ⟨pk', List.mem_cons_of_mem _ hm, he⟩

theorem fst_mem_zipIdx {x i : Nat} : ∀ (l : List Nat) (k : Nat), (x, i) ∈ l.zipIdx k → x ∈ l
  | [], _, h => by simp at h
  | a :: l, k, h => by
    rw [List.zipIdx_cons, List.mem_cons] at h
    rcases h with h | h
    · rw [(Prod.mk.inj h).1]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (fst_mem_zipIdx l (k + 1) h)

theorem liveJmps_sub {F : Facts} {f : Termin} {j : Jmp} (h : j ∈ liveJmps F f) : j ∈ getJmps f := by
  cases f with
  | brn s z o =>
    cases hl : look F s with
    | none => simp_all [liveJmps, getJmps]
    | some n => rcases n with _ | _ | n <;> simp_all [liveJmps, getJmps]
  | brz s z o =>
    cases hl : look F s with
    | none => simp_all [liveJmps, getJmps]
    | some n => rcases n with _ | _ | n <;> simp_all [liveJmps, getJmps]
  | _ => exact h

theorem mem_foldIns {bl : Map Blob} {rev : Map (List Nat)} {E : Map Facts} {o q : Nat} {j : Jmp} :
    (q, j) ∈ foldIns bl rev E o ↔ q ∈ getJa rev o ∧ ∃ F bq, HoonMap.get E q = some F ∧
      HoonMap.get bl q = some bq ∧ j ∈ liveJmps F bq.fin ∧ j.there = o := by
  unfold foldIns
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨q', hq', hm⟩
    cases hF : HoonMap.get E q' with
    | none => simp [hF] at hm
    | some F =>
      cases hb : HoonMap.get bl q' with
      | none => simp [hF, hb] at hm
      | some bq =>
        simp only [hF, hb] at hm
        obtain ⟨j', hj', he⟩ := List.mem_map.1 hm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        obtain ⟨hj1, hj2⟩ := List.mem_filter.1 hj'
        exact ⟨List.mem_eraseDups.1 hq', F, bq, hF, hb, hj1, by simpa using hj2⟩
  · rintro ⟨hq, F, bq, hF, hb, hj, ht⟩
    refine ⟨q, List.mem_eraseDups.2 hq, ?_⟩
    rw [hF, hb]
    exact List.mem_map.2 ⟨j, List.mem_filter.2 ⟨hj, by simpa using ht⟩, rfl⟩

theorem foldBlock_ne {strict : Bool} {bl : Map Blob} {rev : Map (List Nat)} {E : Map Facts} {o o' : Nat}
    (h : o' ≠ o) : HoonMap.get (foldBlock strict bl rev E o) o' = HoonMap.get E o' := by
  unfold foldBlock
  split
  · rfl
  · dsimp only
    split
    · rfl
    · simp only [HoonMap.get_put, h, if_false]

theorem foldBlock_dom {strict : Bool} {bl : Map Blob} {rev : Map (List Nat)} {E : Map Facts} {o q : Nat}
    (h : (HoonMap.get (foldBlock strict bl rev E o) q).isSome) : q = o ∨ (HoonMap.get E q).isSome := by
  by_cases e : q = o
  · exact Or.inl e
  · rw [foldBlock_ne e] at h; exact Or.inr h

/-- **Where a fact of a new block comes from.** -/
theorem foldBlock_facts {strict : Bool} {bl : Map Blob} {rev : Map (List Nat)} {E : Map Facts} {o : Nat}
    {F' : Facts} (hE : HoonMap.get E o = none) (h : HoonMap.get (foldBlock strict bl rev E o) o = some F')
    {x : Nat} (hx : (look F' x).isSome) :
    ∃ b, HoonMap.get bl o = some b ∧
      (((foldIns bl rev E o) ≠ [] ∧ ∀ q ∈ ((foldIns bl rev E o).map (·.1)).eraseDups, (look (endOf E q) x).isSome) ∨
       (∃ q bq, ((foldIns bl rev E o).map (·.1)).eraseDups = [q] ∧ HoonMap.get bl q = some bq ∧
          x ∈ finRegs bq.fin) ∨
       x ∈ b.par ∨ ∃ (i : Nat) (op : Pole), b.body[i]? = some op ∧ (aliasDst op = some x ∨ op = Pole.lob x)) := by
  unfold foldBlock at h
  split at h
  · rw [hE] at h; cases h
  · rename_i b hb
    dsimp only at h
    split at h
    · rw [hE] at h; cases h
    · rw [HoonMap.get_put, if_pos rfl] at h
      cases h
      refine ⟨b, hb, ?_⟩
      rcases look_body _ _ hx with h2 | ⟨i, op, hi, hop⟩
      · refine Or.elim (look_foldl_par ?_ _ _ h2) (fun h1 => ?_) (fun hex => ?_)
        · intro F pk hF
          obtain ⟨p, k⟩ := pk
          dsimp only at hF
          split at hF
          · rcases look_setF hF with e | e
            · exact Or.inr e
            · exact Or.inl e
          · exact Or.inl (look_eraseF hF)
        · generalize hP : ((foldIns bl rev E o).map (·.1)).eraseDups = P at h1
          have hne : P ≠ [] → foldIns bl rev E o ≠ [] := by
            intro hP' e; apply hP'; rw [← hP, e]; simp
          rcases P with _ | ⟨q, _ | ⟨q2, qs⟩⟩
          · simp [look] at h1
          · dsimp only at h1
            split at h1
            · rename_i bq hbq
              rcases look_refine h1 with h1 | h1
              · exact Or.inl ⟨hne (List.cons_ne_nil _ _), fun q' hq' => by
                  rw [List.mem_singleton.1 hq']; exact h1⟩
              · exact Or.inr (Or.inl ⟨q, bq, rfl, hbq, h1⟩)
            · exact Or.inl ⟨hne (List.cons_ne_nil _ _), fun q' hq' => by
                rw [List.mem_singleton.1 hq']; exact h1⟩
          · dsimp only at h1
            obtain ⟨h3, h4⟩ := look_foldl_meet _ _ h1
            refine Or.inl ⟨hne (List.cons_ne_nil _ _), fun q' hq' => ?_⟩
            rcases List.mem_cons.1 hq' with rfl | hq'
            · exact h3
            · exact h4 q' hq'
        · obtain ⟨⟨p, k⟩, hm, he⟩ := hex
          subst he
          exact Or.inr (Or.inr (Or.inl (fst_mem_zipIdx _ _ hm)))
      · exact Or.inr (Or.inr (Or.inr ⟨i, op, hi, hop⟩))

end Fold

theorem LPath.bpath {bl : Map Blob} {E : Map Fold.Facts} {L : List Nat} (h : LPath bl E L) : BPath bl L := by
  induction h with
  | start => exact BPath.start
  | step _ _ hb hj ih => exact BPath.step ih hb (Fold.liveJmps_sub hj)

/-- An `LPath` through blocks where two maps agree is one of the other map. -/
theorem LPath.transfer {bl : Map Blob} {E E' : Map Fold.Facts} {o : Nat}
    (hag : ∀ q, q ≠ o → HoonMap.get E' q = HoonMap.get E q) {L : List Nat} (h : LPath bl E' L) (ho : o ∉ L) :
    LPath bl E L := by
  induction h with
  | start => exact LPath.start
  | @step p q b F j _ hF hb hj ih =>
    have hq : q ≠ o := by
      rintro rfl; exact ho (List.mem_cons_of_mem _ List.mem_cons_self)
    exact LPath.step (ih fun e => ho (List.mem_cons_of_mem _ e)) (by rw [← hag q hq]; exact hF) hb hj

theorem defSite_allDefs {bl : Map Blob} {x J : Nat} {s : Option Nat} (h : DefSite bl x (J, s)) : x ∈ allDefs bl := by
  unfold allDefs
  have hb : ∃ b, HoonMap.get bl J = some b ∧ x ∈ blockDefs b := by
    cases s with
    | none => obtain ⟨b, hb, hx⟩ := h; exact ⟨b, hb, List.mem_append_left _ hx⟩
    | some i =>
      obtain ⟨b, op, hb, hi, hd⟩ := h
      exact ⟨b, hb, List.mem_append_right _ (List.mem_filterMap.2 ⟨op, List.mem_of_getElem? hi, hd⟩)⟩
  obtain ⟨b, hb, hx⟩ := hb
  exact List.mem_flatMap.2 ⟨J, (MapKeys.mem_keys bl J).2 (by simp [hb]), by simp [hb, hx]⟩

theorem defSite_of_blockDefs {bl : Map Blob} {x o : Nat} {b : Blob} (hb : HoonMap.get bl o = some b)
    (h : x ∈ blockDefs b) : ∃ s, DefSite bl x (o, s) := by
  rcases List.mem_append.1 h with h | h
  · exact ⟨none, b, hb, h⟩
  · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hop
    exact ⟨some i, b, op, hb, hi, hd⟩

/-- `DefFirst` and `DefOnceR` at a read: the definition `J` of a register read at `o` (op `i`, or the
end) on a path `o :: p` from `0` is `o` or on `p`. -/
theorem read_def_on_path {bl : Map Blob} (hF : DefFirst bl) (hD : DefOnceR bl) {o : Nat} {p : List Nat}
    {b : Blob} (hp : BPath bl (o :: p)) (hb : HoonMap.get bl o = some b) {i x : Nat}
    (hr : x ∈ ((b.body.drop i).head?.map aliasReads).getD [] ∨ (i = b.body.length ∧ x ∈ finRegs b.fin))
    {J : Nat} {s : Option Nat} (hJ : Reach bl J) (hs : DefSite bl x (J, s)) : J ∈ o :: p := by
  have hR := ssk_bpath_reach hp
  have hone : ∀ o' s', o' ∈ o :: p → DefSite bl x (o', s') → J ∈ o :: p := by
    intro o' s' hm hs'
    have := hD x (J, s) (o', s') hJ hs (hR o' hm) hs'
    rw [(Prod.mk.inj this).1]; exact hm
  rcases hF o p b hp hb i x hr (defSite_allDefs hs) with h | h | ⟨o', hm, b', hb', hx⟩
  · exact hone o none List.mem_cons_self ⟨b, hb, h⟩
  · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 h
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (List.mem_of_mem_take hop)
    exact hone o (some k) List.mem_cons_self ⟨b, op, hb, hk, hd⟩
  · obtain ⟨s', hs'⟩ := defSite_of_blockDefs hb' hx
    exact hone o' s' (List.mem_cons_of_mem _ hm) hs'

/-- **Facts below their definitions**: every fact of a live block on a register with a reachable
definition `J` lies on every live path to the block at or after `J`. -/
def FactsBelow (bl : Map Blob) (E : Map Fold.Facts) : Prop :=
  ∀ o F, HoonMap.get E o = some F → ∀ x, (Fold.look F x).isSome → ∀ J s, Reach bl J → DefSite bl x (J, s) →
    ∀ p, LPath bl E (o :: p) → J ∈ o :: p

theorem idxOf_lt_of_pre {topo pre rest : List Nat} {o x : Nat} (hn : topo.Nodup) (ht : topo = pre ++ o :: rest)
    (hx : x ∈ pre) : topo.idxOf x < topo.idxOf o := by
  subst ht
  have ho : o ∉ pre := fun h => by
    have := List.nodup_append.1 hn
    exact this.2.2 o h o List.mem_cons_self rfl
  rw [List.idxOf_append, List.idxOf_append, if_pos hx, if_neg ho, List.idxOf_cons_self]
  have := List.idxOf_lt_length_of_mem hx
  omega

/-- **One step of the fold keeps `FactsBelow`**, the map's domain being the walked prefix. -/
theorem foldStep_below {strict : Bool} {bl : Map Blob} {topo pre rest : List Nat} {o : Nat}
    (hT : TopoOK bl topo) (hDF : DefFirst bl) (hD : DefOnceR bl) (ht : topo = pre ++ o :: rest)
    {E : Map Fold.Facts} (hdom : ∀ q, (HoonMap.get E q).isSome → q ∈ pre) (hB : FactsBelow bl E) :
    (∀ q, (HoonMap.get (Fold.foldBlock strict bl (revCfg bl topo) E o) q).isSome → q ∈ pre ++ [o]) ∧
      FactsBelow bl (Fold.foldBlock strict bl (revCfg bl topo) E o) := by
  have hn := hT.1
  have hoT : o ∈ topo := by rw [ht]; exact List.mem_append_right _ List.mem_cons_self
  have ho : o ∉ pre := fun h => by
    rw [ht] at hn
    exact (List.nodup_append.1 hn).2.2 o h o List.mem_cons_self rfl
  have hEo : HoonMap.get E o = none := by
    cases e : HoonMap.get E o with
    | none => rfl
    | some _ => exact absurd (hdom o (by rw [e]; rfl)) ho
  have hag : ∀ q, q ≠ o → HoonMap.get (Fold.foldBlock strict bl (revCfg bl topo) E o) q = HoonMap.get E q :=
    fun q h => Fold.foldBlock_ne h
  refine ⟨fun q hq => ?_, ?_⟩
  · rcases Fold.foldBlock_dom hq with rfl | hq
    · exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ (hdom q hq)
  intro o' F hF x hx J s hJ hs p hp
  by_cases e : o' = o
  · subst e
    have hbp := hp.bpath
    obtain ⟨b, hb, hc⟩ := Fold.foldBlock_facts hEo hF hx
    -- a predecessor on the path, if any, is walked and agrees with `E`
    have hpred : ∀ q p', p = q :: p' → q ≠ o' ∧ LPath bl E (q :: p') ∧ ∃ F bq j, HoonMap.get E q = some F ∧
        HoonMap.get bl q = some bq ∧ j ∈ Fold.liveJmps F bq.fin ∧ j.there = o' := by
      intro q p' hpq
      subst hpq
      have hidx := awi_bpath_idx hT hbp rfl
      have hlt := hidx.2 q List.mem_cons_self
      have hqo : q ≠ o' := fun e => by rw [e] at hlt; exact Nat.lt_irrefl _ hlt
      have hnot : o' ∉ q :: p' := fun hm => by
        have := hidx.2 o' hm; exact Nat.lt_irrefl _ this
      cases hp with
      | step hp' hFq hbq hj =>
        rename_i bq Fq j
        refine ⟨hqo, LPath.transfer hag hp' hnot, Fq, bq, j, ?_, hbq, hj, rfl⟩
        rw [← hag q hqo]; exact hFq
    -- no live predecessor of `0`: nothing is walked before it
    have hzero : p = [] → Fold.foldIns bl (revCfg bl topo) E o' = [] := by
      intro hp0
      subst hp0
      cases hp with
      | start =>
        cases e : Fold.foldIns bl (revCfg bl topo) E 0 with
        | nil => rfl
        | cons a l =>
          exfalso
          obtain ⟨q, j⟩ := a
          have hm : (q, j) ∈ Fold.foldIns bl (revCfg bl topo) E 0 := by rw [e]; exact List.mem_cons_self
          obtain ⟨-, Fq, bq, hFq, hbq, hj, hth⟩ := Fold.mem_foldIns.1 hm
          have hqT : q ∈ topo := by rw [ht]; exact List.mem_append_left _ (hdom q (by rw [hFq]; rfl))
          have := (awi_fwd hT hqT hbq (Fold.liveJmps_sub hj)).2
          rw [hth] at this
          obtain ⟨-, h0, -⟩ := hT
          obtain ⟨t, rfl⟩ : ∃ t, topo = 0 :: t := by
            cases topo with
            | nil => simp at h0
            | cons a t => simp at h0; exact ⟨t, by rw [h0]⟩
          rw [List.idxOf_cons_self] at this
          exact Nat.not_lt_zero _ this
    rcases hc with ⟨hne, hall⟩ | ⟨q, bq, hP, hbq, hxf⟩ | hpar | ⟨i, op, hi, hop⟩
    · -- the meet: the path's last predecessor has the fact
      cases p with
      | nil => exact absurd (hzero rfl) hne
      | cons q p' =>
        obtain ⟨-, hq, Fq, bq, j, hFq, hbq, hj, hth⟩ := hpred q p' rfl
        have hqT : q ∈ topo := by rw [ht]; exact List.mem_append_left _ (hdom q (by rw [hFq]; rfl))
        have hm : (q, j) ∈ Fold.foldIns bl (revCfg bl topo) E o' := Fold.mem_foldIns.2
          ⟨by rw [← hth]; exact revCfg_mem hqT hbq (Fold.liveJmps_sub hj), Fq, bq, hFq, hbq, hj, hth⟩
        have hq' := hall q (List.mem_eraseDups.2 (List.mem_map.2 ⟨(q, j), hm, rfl⟩))
        unfold Fold.endOf at hq'
        rw [hFq] at hq'
        exact List.mem_cons_of_mem _ (hB q Fq hFq x hq' J s hJ hs p' hq)
    · -- the refinement after the one predecessor: its end reads `x`
      cases p with
      | nil =>
        have := hzero rfl
        rw [this] at hP; simp at hP
      | cons q' p' =>
        obtain ⟨-, hq, Fq, bq', j, hFq, hbq', hj, hth⟩ := hpred q' p' rfl
        have hqT : q' ∈ topo := by rw [ht]; exact List.mem_append_left _ (hdom q' (by rw [hFq]; rfl))
        have hm : (q', j) ∈ Fold.foldIns bl (revCfg bl topo) E o' := Fold.mem_foldIns.2
          ⟨by rw [← hth]; exact revCfg_mem hqT hbq' (Fold.liveJmps_sub hj), Fq, bq', hFq, hbq', hj, hth⟩
        have hq'P : q' ∈ ((Fold.foldIns bl (revCfg bl topo) E o').map (·.1)).eraseDups :=
          List.mem_eraseDups.2 (List.mem_map.2 ⟨(q', j), hm, rfl⟩)
        rw [hP, List.mem_singleton] at hq'P
        subst hq'P
        rw [hbq] at hbq'
        cases hbq'
        exact List.mem_cons_of_mem _ (read_def_on_path hDF hD hq.bpath hbq (i := bq.body.length)
          (Or.inr ⟨rfl, hxf⟩) hJ hs)
    · -- a parameter of the block
      have := hD x (J, s) (o', none) hJ hs (ssk_bpath_reach hbp o' List.mem_cons_self) ⟨b, hb, hpar⟩
      rw [(Prod.mk.inj this).1]; exact List.mem_cons_self
    · rcases hop with hd | rfl
      · -- the destination of an op
        have := hD x (J, s) (o', some i) hJ hs (ssk_bpath_reach hbp o' List.mem_cons_self) ⟨b, op, hb, hi, hd⟩
        rw [(Prod.mk.inj this).1]; exact List.mem_cons_self
      · -- the register of a `%lob`, which the op reads
        refine read_def_on_path hDF hD hbp hb (i := i) (Or.inl ?_) hJ hs
        rw [List.head?_drop, hi]
        simp [aliasReads, aliasDst, poleRegs]
  · -- an older block: its paths do not pass the new one
    rw [hag o' e] at hF
    have hpre := hdom o' (by rw [hF]; rfl)
    have hidx := awi_bpath_idx hT hp.bpath rfl
    have hlt := idxOf_lt_of_pre hn ht hpre
    have hnot : o ∉ o' :: p := fun hm => by
      rcases List.mem_cons.1 hm with h | h
      · exact e h.symm
      · have := hidx.2 o h; omega
    exact hB o' F hF x hx J s hJ hs p (LPath.transfer hag hp hnot)

theorem foldl_below {strict : Bool} {bl : Map Blob} {topo : List Nat} (hT : TopoOK bl topo) (hF : DefFirst bl)
    (hD : DefOnceR bl) : ∀ (rest pre : List Nat) (E : Map Fold.Facts), topo = pre ++ rest →
      (∀ q, (HoonMap.get E q).isSome → q ∈ pre) → FactsBelow bl E →
      FactsBelow bl (rest.foldl (Fold.foldBlock strict bl (revCfg bl topo)) E)
  | [], _, _, _, _, hB => hB
  | o :: rest, pre, E, ht, hdom, hB => by
    obtain ⟨hdom', hB'⟩ := foldStep_below (strict := strict) hT hF hD ht hdom hB
    exact foldl_below hT hF hD rest (pre ++ [o]) _ (by rw [ht]; simp) hdom' hB'

/-- **A fold fact lies below the definition of its register** (track O17's first lemma): when the
end facts `F` of a live block `o` have a fact on `x`, defined at the reachable block `J`, every live
path of the fold from `0` to `o` passes `J`. -/
theorem fold_fact_path {strict : Bool} {bl : Map Blob} {topo : List Nat} {E : Map Fold.Facts}
    (hf : foldRun strict bl = some (topo, E)) (hA : Acyclic bl) (hF : DefFirst bl) (hD : DefOnceR bl)
    {o : Nat} {F : Fold.Facts} (hE : HoonMap.get E o = some F) {x : Nat} (hx : (Fold.look F x).isSome)
    {J : Nat} {s : Option Nat} (hJ : Reach bl J) (hs : DefSite bl x (J, s)) {p : List Nat}
    (hp : LPath bl E (o :: p)) : J ∈ o :: p := by
  unfold foldRun at hf
  obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.1 hf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  have hT := bbTopo_ok hA ht
  refine foldl_below hT hF hD _ [] HoonMap.empty rfl (fun q h => ?_) (fun o F h => ?_) o F hE x hx J s hJ hs p hp
  · rw [HoonMap.get_empty] at h; cases h
  · rw [HoonMap.get_empty] at h; cases h

end Opt
end SkaModel
end Formalization
