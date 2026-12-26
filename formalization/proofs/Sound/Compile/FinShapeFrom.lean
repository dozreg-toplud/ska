import proofs.Sound.Compile.FinShapeInto
import proofs.Sound.Run.RunZero

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The arm `+laze-from` against `+soft-from` with `+from`

The step law of the relation by blocks (`RelB` of `FinShapeBlocks.lean`) for the fetch of a part: where
`+soft-from` and then `+from` answer on a lazy need related by blocks to a `laze`, `+laze-from` answers on the
`laze`, and the two results are related by blocks in the state behind (`from_rel`).

* `fromOrd_eq`: the trap of `+laze-from-sure` is `embO` (the shape of `+from-path`) at every axis not 0.
* `emb_apart`, `emb_uni`, `pieces_emb`, `emb_blk`: `emb` (a shape as the shape of the noun that holds it at the
  axis, `none` staying `none`) keeps pieces apart and goes through the union of a block of pieces.
* `fromSure_rel`: `+from-sure` and `+laze-from-sure` on related sure parts; `fromSure_ord`, `fromSureS_char`: the
  two read on shapes, for a sure part that asks for something.
* `SFR`: the `spin` of `+soft-from` as a relation (an entry at a block stays, an entry at a soft label goes to the
  fresh label `bo-gen`); `FE`: the `turn` of `+from` as a relation.
* `sfr_block`: the `spin` over a block of soft labels of one call; `fe_blk`: the `turn` over a block.

The premise beside those of the arm `+into`: no entry of the lazy need is empty (`sureEmpty`); the law hands it
back for the result.  It is needed: an empty piece of a block would get the look at the axis itself in `+from-sure`
where the one entry of the `laze` gets none.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Formalization.SkaModel.Raw.RawStGenCheck (TM)
open Lazy

/-! ## The algebra: `emb` and blocks of pieces -/

/-- The trap of `+laze-from-sure` is the shape of `+from-path`. -/
theorem fromOrd_eq (x : NeedOrd) : ∀ (a : Nat), a ≠ 0 → fromOrd a x = some (embO a x) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro h0
    by_cases h1 : a = 1
    · subst h1; rw [fromOrd, ite_eq_left rfl, embO_le (Nat.le_refl 1)]
    · have h2 : 2 ≤ a := by omega
      rw [fromOrd, ite_eq_right h1, ite_eq_right h0, embO_step h2]
      by_cases hc : cap a = 2
      · rw [ite_eq_left hc, ite_eq_left hc, ih _ (mas_lt a h2) (mas_ne0 h2)]; rfl
      · rw [ite_eq_right hc, ite_eq_right hc, ih _ (mas_lt a h2) (mas_ne0 h2)]; rfl

theorem emb_apart {u v : NeedOrd} (h : Apart u v) (a : Nat) : Apart (emb a u) (emb a v) := by
  by_cases hu : u = NeedOrd.none
  · subst hu; rw [emb_none]; exact Apart.none_l _
  · by_cases hv : v = NeedOrd.none
    · subst hv; rw [emb_none]; exact Apart.none_r _
    · rw [emb_ne hu, emb_ne hv]; exact embO_apart h a

theorem emb_uni {u v : NeedOrd} (hu : NormO u) (hv : NormO v) (a : Nat) :
    emb a (uniOrd u v) = uniOrd (emb a u) (emb a v) := by
  by_cases eu : u = NeedOrd.none
  · subst eu; rw [uni_none_l, emb_none, uni_none_l]
  · by_cases ev : v = NeedOrd.none
    · subst ev; rw [uni_none_r, emb_none, uni_none_r]
    · rw [emb_ne eu, emb_ne ev, emb_ne (uniOrd_ne_none hu hv eu), embO_uni hu hv eu a]

theorem pieces_emb {l : List NeedOrd} (h : Pieces l) (a : Nat) : Pieces (l.map (emb a)) :=
  ⟨fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact emb_pc (h.1 x hx) a,
    List.pairwise_map.2 (h.2.imp_of_mem (fun ha hb hab => emb_apart hab a))⟩

/-- `emb` goes through the union of a block of pieces. -/
theorem emb_blk (a : Nat) : ∀ (l : List NeedOrd), Pieces l → emb a (blkU l) = blkU (l.map (emb a))
  | [], _ => emb_none a
  | x :: l, h => by
    have ih := emb_blk a l h.tail
    obtain ⟨pcl, _⟩ := blk_facts l h.tail
    have hd := pieces_emb h a
    rw [List.map_cons] at hd
    rw [blkU_cons h, List.map_cons, blkU_cons hd, emb_uni pcl.norm (h.1 x List.mem_cons_self).norm, ih]

/-! ## `+from-sure` and `+laze-from-sure` -/

/-- The looks behind `+from-sure`. -/
def FLk (axe : Nat) (lok : LS) (y : Nat) : Prop := ∃ a ∈ HoonSet.toList lok, y = Hoon.pegF axe a

/-- `+from-sure` and `+laze-from-sure` on related sure parts. -/
theorem fromSure_rel {axe : Nat} {s : SureO LS} {t t' : Sure LS} (hn : s.ned = needToOrd t.ned)
    (hl : SetEq s.lok t.lok) (h : fromSure axe t = some t') :
    ∃ s', fromSureS axe s = some s' ∧ s'.ned = needToOrd t'.ned ∧ SetEq s'.lok t'.lok := by
  have tl := toList_ext hl
  have hie : HoonSet.isEmpty s.lok = HoonSet.isEmpty t.lok :=
    Bool.eq_iff_iff.2 (by rw [HoonSet.isEmpty_iff, HoonSet.isEmpty_iff, tl])
  unfold fromSure at h
  unfold fromSureS
  by_cases h0 : axe = 0
  · rw [ite_eq_left h0] at h; cases h
  rw [ite_eq_right h0] at h; rw [ite_eq_right h0]
  by_cases hz : 0 ∈ HoonSet.toList t.lok
  · rw [ite_eq_left hz] at h; cases h
  rw [ite_eq_right hz] at h; rw [ite_eq_right (show ¬ 0 ∈ HoonSet.toList s.lok from by rw [tl]; exact hz)]
  by_cases hnn : t.ned = Need.none
  · have hs : s.ned = NeedOrd.none := by rw [hn, hnn]; rfl
    rw [ite_eq_left hnn] at h; rw [ite_eq_left hs]
    by_cases h1 : axe = 1
    · rw [ite_eq_left h1] at h; cases h
    rw [ite_eq_right h1] at h; rw [ite_eq_right h1]
    cases h
    refine ⟨_, rfl, rfl, fun y => ?_⟩
    show y ∈ HoonSet.toList (if HoonSet.isEmpty s.lok = true then (setOne axe : LS)
        else setRun (Hoon.pegF axe) s.lok) ↔
      y ∈ HoonSet.toList (if HoonSet.isEmpty t.lok = true then (setOne axe : LS) else setRun (Hoon.pegF axe) t.lok)
    rw [hie]
    by_cases he : HoonSet.isEmpty t.lok = true
    · rw [ite_eq_left he, ite_eq_left he]
    · rw [ite_eq_right he, ite_eq_right he, zmem_setRun, zmem_setRun, tl]
  · have hs : s.ned ≠ NeedOrd.none := fun e => hnn (ord_eq_none.1 (by rw [← hn]; exact e))
    rw [ite_eq_right hnn] at h; rw [ite_eq_right hs, fromOrd_eq _ axe h0]
    cases h
    refine ⟨_, rfl, ?_, fun y => ?_⟩
    · show embO axe s.ned = needToOrd (fromPath t.ned axe)
      rw [ord_fromPath, hn]
    · show y ∈ HoonSet.toList (setRun (Hoon.pegF axe) s.lok) ↔ y ∈ HoonSet.toList (setRun (Hoon.pegF axe) t.lok)
      rw [zmem_setRun, zmem_setRun, tl]

/-- `+from-sure` of a sure part that asks for something, read on shapes. -/
theorem fromSure_ord {axe : Nat} {t t' : Sure LS} (h : fromSure axe t = some t') (hne : sureEmpty t = false) :
    axe ≠ 0 ∧ needToOrd t'.ned = emb axe (needToOrd t.ned) ∧ (t.ned = Need.none → axe ≠ 1) ∧
      ∀ y, y ∈ HoonSet.toList t'.lok ↔ FLk axe t.lok y := by
  unfold fromSure at h
  by_cases h0 : axe = 0
  · rw [ite_eq_left h0] at h; cases h
  rw [ite_eq_right h0] at h
  by_cases hz : 0 ∈ HoonSet.toList t.lok
  · rw [ite_eq_left hz] at h; cases h
  rw [ite_eq_right hz] at h
  by_cases hn : t.ned = Need.none
  · rw [ite_eq_left hn] at h
    by_cases h1 : axe = 1
    · rw [ite_eq_left h1] at h; cases h
    rw [ite_eq_right h1] at h
    have hem : ¬ HoonSet.isEmpty t.lok = true := fun he => by
      have : sureEmpty t = true := by
        unfold sureEmpty
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hn, (HoonSet.small_iff _).2 fun a ha => ?_⟩
        rw [(HoonSet.isEmpty_iff _).1 he] at ha; exact absurd ha List.not_mem_nil
      rw [hne] at this; cases this
    rw [ite_eq_right hem] at h
    cases h
    refine ⟨h0, ?_, fun _ => h1, fun y => zmem_setRun _ _ _⟩
    show needToOrd Need.none = _
    rw [hn]; exact (emb_none axe).symm
  · rw [ite_eq_right hn] at h
    cases h
    refine ⟨h0, ?_, fun e => absurd e hn, fun y => zmem_setRun _ _ _⟩
    show needToOrd (fromPath t.ned axe) = _
    rw [ord_fromPath, emb_ne (fun e => hn (ord_eq_none.1 e))]

/-- `+laze-from-sure` of a sure part that asks for something, read on shapes. -/
theorem fromSureS_char {axe : Nat} (h0 : axe ≠ 0) (s : SureO LS) (h1 : s.ned = NeedOrd.none → axe ≠ 1)
    (hem : s.ned = NeedOrd.none → HoonSet.toList s.lok ≠ []) (hz : 0 ∉ HoonSet.toList s.lok) :
    ∃ lk, fromSureS axe s = some ⟨emb axe s.ned, lk⟩ ∧ ∀ y, y ∈ HoonSet.toList lk ↔ FLk axe s.lok y := by
  unfold fromSureS
  rw [ite_eq_right h0, ite_eq_right (show ¬ 0 ∈ HoonSet.toList s.lok from hz)]
  by_cases hn : s.ned = NeedOrd.none
  · have he : ¬ HoonSet.isEmpty s.lok = true := fun he => hem hn ((HoonSet.isEmpty_iff _).1 he)
    rw [ite_eq_left hn, ite_eq_right (h1 hn), ite_eq_right he, hn, emb_none]
    exact ⟨_, rfl, fun y => zmem_setRun _ _ _⟩
  · rw [ite_eq_right hn, fromOrd_eq _ axe h0, emb_ne hn]
    exact ⟨_, rfl, fun y => zmem_setRun _ _ _⟩

/-- A soft entry of the `laze` against a block that is not empty and has no empty entry asks for something. -/
theorem soft_nemp {s : SureO LS} {D : List (LazyEnt LS)} (hD : D ≠ []) (hne : ∀ y ∈ D, sureEmpty y.sure = false)
    (hp : Pieces (D.map ndO)) (hn : s.ned = blkU (D.map ndO))
    (hl : ∀ y, y ∈ HoonSet.toList s.lok ↔ ∃ x ∈ D, y ∈ HoonSet.toList x.sure.lok) : sureEmptyO s = false := by
  cases hs : sureEmptyO s with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil D hD
    unfold sureEmptyO at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    have hn0 : ndO y = NeedOrd.none := blkU_none _ hp (by rw [← hn]; exact hs.1) _ (List.mem_map_of_mem hy)
    have hsm : ∀ a ∈ HoonSet.toList y.sure.lok, a = 1 := fun a ha =>
      (HoonSet.small_iff _).1 hs.2 a ((hl a).2 ⟨y, hy, ha⟩)
    have : sureEmpty y.sure = true := by
      unfold sureEmpty
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨ord_eq_none.1 hn0, (HoonSet.small_iff _).2 hsm⟩
    rw [hne y hy] at this; cases this

/-! ## The `spin` of `+soft-from` and the `turn` of `+from`, as relations -/

/-- The `spin` of `+soft-from`: an entry at a block stays; an entry at a soft label goes to the fresh label
`bo-gen`, the old label retired, the part named anew with the prefix grown by the axis. -/
inductive SFR (axe : Nat) : List (LazyEnt LS) → GenSf TM → List (LazyEnt LS) → GenSf TM → Prop
  | nil (st : GenSf TM) : SFR axe [] st [] st
  | keep {e : LazyEnt LS} {rest r : List (LazyEnt LS)} {st st' : GenSf TM} :
      HoonMap.get st.sofp e.o = Option.none → SFR axe rest st r st' → SFR axe (e :: rest) st (e :: r) st'
  | soft {e : LazyEnt LS} {p : SoftPart} {rest r : List (LazyEnt LS)} {st st' : GenSf TM} :
      HoonMap.get st.sofp e.o = some p →
      SFR axe rest ⟨{ st.g with bo := st.g.bo + 1 }, st.soft,
        HoonMap.put (HoonMap.del st.sofp e.o) st.g.bo (fromPart axe p)⟩ r st' →
      SFR axe (e :: rest) st ({ e with o := st.g.bo } :: r) st'

theorem sfr_of_ents (axe : Nat) : ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM) (es' : List (LazyEnt LS)),
    softFromEnts axe es s = some (es', s') → SFR axe es s es' s'
  | [], s, s', es', h => by
    have h' : some (([] : List (LazyEnt LS)), s) = some (es', s') := h
    cases h'; exact SFR.nil s
  | e :: rest, s, s', es', h => by
    unfold softFromEnts at h
    obtain ⟨e', s1, h1, h⟩ := bind_some h
    obtain ⟨r, sX, h2, h⟩ := bind_some h
    have h' : some (e' :: r, sX) = some (es', s') := h
    cases h'
    rcases softFromEnt_spec h1 with ⟨hn, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩
    · exact SFR.keep hn (sfr_of_ents axe rest _ _ _ h2)
    · exact SFR.soft hp (sfr_of_ents axe rest _ _ _ h2)

theorem sfr_same (axe : Nat) : ∀ (es : List (LazyEnt LS)) (s : GenSf TM),
    (∀ e ∈ es, HoonMap.get s.sofp e.o = Option.none) → SFR axe es s es s
  | [], s, _ => SFR.nil s
  | e :: rest, s, h =>
    SFR.keep (h e List.mem_cons_self) (sfr_same axe rest s fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- `+soft-from` is its `spin`, whichever of its three exits is taken. -/
theorem sfr_of_softFrom {axe : Nat} {z z1 : Lazy LS} {s s1 : GenSf TM} (h : softFrom axe z s = some (z1, s1)) :
    z1.sure = z.sure ∧ SFR axe z.ents s z1.ents s1 := by
  unfold softFrom at h
  by_cases he : z.ents.isEmpty = true
  · rw [ite_eq_left he] at h
    cases h
    refine ⟨rfl, sfr_same axe _ _ (fun e hin => ?_)⟩
    rw [List.isEmpty_iff] at he
    rw [he] at hin; cases hin
  · rw [ite_eq_right he] at h
    by_cases ha : (!(z.ents.any fun e => (HoonMap.get s.sofp e.o).isSome)) = true
    · rw [ite_eq_left ha] at h
      cases h
      refine ⟨rfl, sfr_same axe _ _ (fun e hin => ?_)⟩
      cases hg : HoonMap.get s.sofp e.o with
      | none => rfl
      | some p =>
        have : (z.ents.any fun e => (HoonMap.get s.sofp e.o).isSome) = true :=
          List.any_eq_true.2 ⟨e, hin, by rw [hg]; rfl⟩
        rw [this] at ha; cases ha
    · rw [ite_eq_right ha] at h
      cases hx : softFromEnts axe z.ents s with
      | none =>
        have h' : (softFromEnts axe z.ents s).bind (fun p => some ((⟨z.sure, p.1⟩ : Lazy LS), p.2)) =
            some (z1, s1) := h
        rw [hx] at h'; cases h'
      | some r =>
        have h' : (softFromEnts axe z.ents s).bind (fun p => some ((⟨z.sure, p.1⟩ : Lazy LS), p.2)) =
            some (z1, s1) := h
        rw [hx] at h'
        cases h'
        exact ⟨rfl, sfr_of_ents axe _ _ _ _ hx⟩

/-- The `turn` of `+from` over the entries. -/
inductive FE (axe : Nat) : List (LazyEnt LS) → List (LazyEnt LS) → Prop
  | nil : FE axe [] []
  | cons {e : LazyEnt LS} {t' : Sure LS} {rest r : List (LazyEnt LS)} :
      fromSure axe e.sure = some t' → sureEmpty t' = false → FE axe rest r →
      FE axe (e :: rest) (⟨e.o, e.way, t'⟩ :: r)

/-- The `turn` of `+from` returns only where no entry has a look 0 (`fromSure_look0`). -/
theorem fe_look0 {axe : Nat} : ∀ (b d : List (LazyEnt LS)), FE axe b d →
    ∀ x ∈ b, 0 ∉ HoonSet.toList x.sure.lok := by
  intro b d h
  induction h with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | @cons e t' rest r h1 _ _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact fromSure_look0 h1
    · exact ih x hx

theorem fromEnts_cons {axe : Nat} {e : LazyEnt LS} {rest es' : List (LazyEnt LS)}
    (h : fromEnts axe (e :: rest) = some es') :
    ∃ t' r, fromSure axe e.sure = some t' ∧ sureEmpty t' = false ∧ fromEnts axe rest = some r ∧
      es' = ⟨e.o, e.way, t'⟩ :: r := by
  unfold fromEnts at h
  obtain ⟨t', h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e', h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨r, h3, h4⟩ := Option.map_eq_some_iff.1 h
  have h2' : (if sureEmpty t' = true then Option.none else some (⟨e.o, e.way, t'⟩ : LazyEnt LS)) = some e' := h2
  by_cases hs : sureEmpty t' = true
  · rw [ite_eq_left hs] at h2'; cases h2'
  · rw [ite_eq_right hs] at h2'
    cases h2'
    exact ⟨t', r, h1, by simpa using hs, h3, h4.symm⟩

theorem fe_of_ents (axe : Nat) : ∀ (es es' : List (LazyEnt LS)), fromEnts axe es = some es' → FE axe es es'
  | [], es', h => by
    have h' : some ([] : List (LazyEnt LS)) = some es' := h
    cases h'; exact FE.nil
  | e :: rest, es', h => by
    obtain ⟨t', r, h1, h2, h3, rfl⟩ := fromEnts_cons h
    exact FE.cons h1 h2 (fe_of_ents axe rest r h3)

theorem fe_app {axe : Nat} : ∀ (a b es' : List (LazyEnt LS)), FE axe (a ++ b) es' →
    ∃ a' b', FE axe a a' ∧ FE axe b b' ∧ es' = a' ++ b'
  | [], b, es', h => ⟨[], es', FE.nil, h, rfl⟩
  | e :: a, b, es', h => by
    have h' : FE axe (e :: (a ++ b)) es' := h
    cases h' with
    | cons h1 h2 h3 =>
      obtain ⟨a', b', i1, i2, rfl⟩ := fe_app a b _ h3
      exact ⟨_ :: a', b', FE.cons h1 h2 i1, i2, rfl⟩

/-! ## The clauses of the looks through `+from-sure` -/

theorem noneAt_embO : ∀ (axe : Nat), 1 ≤ axe → ∀ (ned : NeedOrd) (a : Nat), 1 ≤ a → NoneAt ned a →
    NoneAt (embO axe ned) (Hoon.pegF axe a) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro h1 ned a ha h
    by_cases hax : axe = 1
    · subst hax; rw [embO_le (Nat.le_refl 1), zpeg_left a ha]; exact h
    · have h2 : 2 ≤ axe := by omega
      obtain ⟨c1, c2⟩ := capmas_zpeg axe h2 a ha
      have IH := ih (mas axe) (mas_lt axe h2) (ax_mas_pos axe h2) ned a ha h
      rw [embO_step h2]
      by_cases hc : cap axe = 2
      · rw [ite_eq_left hc]
        exact noneAt_pair.2 ⟨pegF_ge axe h2 a ha, by rw [c1, ite_eq_left hc, c2]; exact IH⟩
      · rw [ite_eq_right hc]
        exact noneAt_pair.2 ⟨pegF_ge axe h2 a ha, by rw [c1, ite_eq_right hc, c2]; exact IH⟩

theorem lkS_emb {axe : Nat} (h0 : axe ≠ 0) {s : SureO LS} {lk : LS} (hS : LkSs s)
    (k : ∀ y, y ∈ HoonSet.toList lk ↔ FLk axe s.lok y) : LkSs (⟨emb axe s.ned, lk⟩ : SureO LS) := by
  intro y hy
  obtain ⟨a, ha, e⟩ := (k y).1 hy
  obtain ⟨h2, hn⟩ := hS a ha
  rw [e]
  refine ⟨?_, ?_⟩
  · by_cases hax : axe = 1
    · subst hax; rw [zpeg_left a (by omega)]; exact h2
    · exact pegF_ge axe (by omega) a (by omega)
  · show NoneAt (emb axe s.ned) _
    by_cases hn0 : s.ned = NeedOrd.none
    · rw [hn0, emb_none]; exact noneAt_none _
    · rw [emb_ne hn0]; exact noneAt_embO axe (by omega) s.ned a (by omega) hn

/-- (DC) through the looks behind `+from-sure`. -/
theorem dc_emb {axe : Nat} (h0 : axe ≠ 0) {le lx : LS}
    (h : ∀ u ∈ HoonSet.toList lx, ∀ w ∈ HoonSet.toList le, Und u w → w ∈ HoonSet.toList lx)
    (hx1 : ∀ a ∈ HoonSet.toList lx, 1 ≤ a) (he1 : ∀ b ∈ HoonSet.toList le, 1 ≤ b)
    {u w : Nat} (hu : FLk axe lx u) (hw : FLk axe le w) (huw : Und u w) : FLk axe lx w := by
  obtain ⟨a, ha, eu⟩ := hu
  obtain ⟨b, hb, ew⟩ := hw
  obtain ⟨r, hr, e⟩ := huw
  have eb : b = Hoon.pegF a r := by
    apply mpeg_inj (a := axe) (by omega) b (he1 b hb) _ (mpeg_pos (hx1 a ha) (by omega))
    rw [← ew, e, eu, mpeg_assoc axe (hx1 a ha) r (by omega)]
  exact ⟨b, h a ha b hb ⟨r, hr, eb⟩, ew⟩

/-- **The `turn` of `+from` over a block** of entries none of which is empty: the shapes are placed at the axis,
the looks are pegged, the labels and the ways stay, and no entry behind is empty. -/
theorem fe_blk {axe : Nat} : ∀ (b d : List (LazyEnt LS)), FE axe b d → (∀ x ∈ b, sureEmpty x.sure = false) →
    d.map ndO = (b.map ndO).map (emb axe) ∧
    (∀ y, (∃ e ∈ d, y ∈ HoonSet.toList e.sure.lok) ↔ ∃ s ∈ b.map (·.sure), FLk axe s.lok y) ∧
    (∀ y ∈ d, sureEmpty y.sure = false ∧ ∃ x ∈ b, y.o = x.o ∧ y.way = x.way) ∧
    (∀ s ∈ b.map (·.sure), axe ≠ 0 ∧ (s.ned = Need.none → axe ≠ 1)) ∧
    (∀ y ∈ d, ∃ x ∈ b, needToOrd y.sure.ned = emb axe (needToOrd x.sure.ned) ∧
      ∀ a, a ∈ HoonSet.toList y.sure.lok ↔ FLk axe x.sure.lok a) := by
  intro b d h
  induction h with
  | nil =>
    intro _
    refine ⟨rfl, fun y => ⟨?_, ?_⟩, fun y hy => absurd hy List.not_mem_nil, fun s hs => absurd hs List.not_mem_nil,
      fun y hy => absurd hy List.not_mem_nil⟩
    · rintro ⟨e, he, _⟩; exact absurd he List.not_mem_nil
    · rintro ⟨s, hs, _⟩; exact absurd hs List.not_mem_nil
  | @cons e t' rest r h1 h2 _ ih =>
    intro hne
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (fun x hx => hne x (List.mem_cons_of_mem _ hx))
    obtain ⟨f0, f1, f2, f3⟩ := fromSure_ord h1 (hne e List.mem_cons_self)
    refine ⟨?_, fun y => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [List.map_cons]
      rw [i1]
      show needToOrd t'.ned :: _ = _
      rw [f1]; rfl
    · rintro ⟨x, hx, hy⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨e.sure, List.mem_map_of_mem List.mem_cons_self, (f3 y).1 hy⟩
      · obtain ⟨s, hs, hf⟩ := (i2 y).1 ⟨x, hx, hy⟩
        exact ⟨s, by rw [List.map_cons]; exact List.mem_cons_of_mem _ hs, hf⟩
    · rintro ⟨s, hs, hf⟩
      rw [List.map_cons] at hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨_, List.mem_cons_self, (f3 y).2 hf⟩
      · obtain ⟨x, hx, hy⟩ := (i2 y).2 ⟨s, hs, hf⟩
        exact ⟨x, List.mem_cons_of_mem _ hx, hy⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨h2, e, List.mem_cons_self, rfl, rfl⟩
      · obtain ⟨a, x, hx, b⟩ := i3 y hy
        exact ⟨a, x, List.mem_cons_of_mem _ hx, b⟩
    · intro s hs
      rw [List.map_cons] at hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨f0, f2⟩
      · exact i4 s hs
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨e, List.mem_cons_self, f1, f3⟩
      · obtain ⟨x, hx, hh⟩ := i5 y hy
        exact ⟨x, List.mem_cons_of_mem _ hx, hh⟩

/-- **The `spin` of `+soft-from` over a block of soft labels of one call**: every entry goes to a fresh label that
names the same call, with its sure part and its way; the frame of the labels. -/
theorem sfr_block {axe c : Nat} : ∀ (blk rs : List (LazyEnt LS)) (st st' : GenSf TM) (ze1 : List (LazyEnt LS)),
    (∀ x ∈ blk, ∃ p, HoonMap.get st.sofp x.o = some p ∧ p.o = c) → LabOK st → (∀ x ∈ blk, x.o < st.g.bo) →
    blk.Pairwise (fun x y => x.o ≠ y.o) → SFR axe (blk ++ rs) st ze1 st' →
    ∃ b1 r1 st1, ze1 = b1 ++ r1 ∧ SFR axe rs st1 r1 st' ∧ Frm blk st st1 ∧
      b1.map (·.sure) = blk.map (·.sure) ∧
      ∀ y ∈ b1, st.g.bo ≤ y.o ∧ y.o < st1.g.bo ∧ (∃ q, HoonMap.get st1.sofp y.o = some q ∧ q.o = c) ∧
        ∃ x ∈ blk, y.way = x.way := by
  intro blk
  induction blk with
  | nil =>
    intro rs st st' ze1 _ hlab _ _ h
    exact ⟨[], ze1, st, rfl, h, ⟨Nat.le_refl _, hlab, fun _ _ _ => rfl, fun _ _ h => h⟩, rfl,
      fun y hy => absurd hy List.not_mem_nil⟩
  | cons x blk ih =>
    intro rs st st' ze1 hsoft hlab hfr hnd h
    have h' : SFR axe (x :: (blk ++ rs)) st ze1 st' := h
    obtain ⟨p0, hp0, hpo⟩ := hsoft x List.mem_cons_self
    have hxlt := hfr x List.mem_cons_self
    cases h' with
    | keep hg _ => rw [hp0] at hg; cases hg
    | @soft _ p _ r _ _ hg hr =>
      have ep : p0 = p := by rw [hp0] at hg; exact Option.some.inj hg
      subst ep
      have hs1 : ∀ l, HoonMap.get (HoonMap.put (HoonMap.del st.sofp x.o) st.g.bo (fromPart axe p0)) l =
          if l = st.g.bo then some (fromPart axe p0) else if l = x.o then Option.none
            else HoonMap.get st.sofp l := by
        intro l; rw [HoonMap.get_put, HoonMap.get_del]
      have hx_ne : ∀ y ∈ blk, x.o ≠ y.o := (List.pairwise_cons.1 hnd).1
      obtain ⟨b1, r1, st1, rfl, hr1, F, hsu, hb1⟩ := ih rs _ st' r
        (fun y hy => by
          obtain ⟨q, hq, hqo⟩ := hsoft y (List.mem_cons_of_mem _ hy)
          have hyl := hfr y (List.mem_cons_of_mem _ hy)
          refine ⟨q, ?_, hqo⟩
          show HoonMap.get (HoonMap.put (HoonMap.del st.sofp x.o) st.g.bo (fromPart axe p0)) y.o = some q
          rw [hs1, ite_eq_right (by omega), ite_eq_right (fun e => hx_ne y hy e.symm)]; exact hq)
        (fun l q hq => by
          have hq' : HoonMap.get (HoonMap.put (HoonMap.del st.sofp x.o) st.g.bo (fromPart axe p0)) l = some q := hq
          show l < st.g.bo + 1
          rw [hs1] at hq'
          by_cases e1 : l = st.g.bo
          · omega
          · rw [ite_eq_right e1] at hq'
            by_cases e2 : l = x.o
            · rw [ite_eq_left e2] at hq'; cases hq'
            · rw [ite_eq_right e2] at hq'
              have := hlab l q hq'; omega)
        (fun y hy => by
          show y.o < st.g.bo + 1
          have := hfr y (List.mem_cons_of_mem _ hy); omega)
        (List.pairwise_cons.1 hnd).2 hr
      have fbo : st.g.bo + 1 ≤ st1.g.bo := F.bo
      refine ⟨{ x with o := st.g.bo } :: b1, r1, st1, rfl, hr1, ?_, ?_, ?_⟩
      · refine ⟨by omega, F.lab, fun lb hl hne => ?_, fun lb hl hn => ?_⟩
        · rw [F.old lb (by show lb < st.g.bo + 1; omega) (fun y hy => hne y (List.mem_cons_of_mem _ hy))]
          show HoonMap.get (HoonMap.put (HoonMap.del st.sofp x.o) st.g.bo (fromPart axe p0)) lb = _
          rw [hs1, ite_eq_right (by omega), ite_eq_right (fun e => hne x List.mem_cons_self e.symm)]
        · apply F.non lb (by show lb < st.g.bo + 1; omega)
          show HoonMap.get (HoonMap.put (HoonMap.del st.sofp x.o) st.g.bo (fromPart axe p0)) lb = _
          rw [hs1, ite_eq_right (by omega)]
          by_cases e2 : lb = x.o
          · rw [ite_eq_left e2]
          · rw [ite_eq_right e2]; exact hn
      · rw [List.map_cons, List.map_cons, hsu]
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · refine ⟨Nat.le_refl _, by show st.g.bo < st1.g.bo; omega, ⟨fromPart axe p0, ?_, hpo⟩, x,
            List.mem_cons_self, rfl⟩
          show HoonMap.get st1.sofp st.g.bo = _
          rw [F.old st.g.bo (by show st.g.bo < st.g.bo + 1; omega) (fun z hz e => by
            have := hfr z (List.mem_cons_of_mem _ hz); omega)]
          show HoonMap.get (HoonMap.put (HoonMap.del st.sofp x.o) st.g.bo (fromPart axe p0)) st.g.bo = _
          rw [hs1, ite_eq_left rfl]
        · obtain ⟨w1, w2, w3, z, hz, w4⟩ := hb1 y hy
          have w1' : st.g.bo + 1 ≤ y.o := w1
          exact ⟨by omega, w2, w3, z, List.mem_cons_of_mem _ hz, w4⟩

/-! ## The step law -/

set_option maxHeartbeats 1600000 in
/-- **The `spin` of `+soft-from` and the `turn` of `+from` keep the relation by blocks.** -/
theorem from_ents {sofs : LS} {ρ : Rens} {axe : Nat} {sofp : TM SoftPart} {le : List (LazeEnt LS)}
    {ze : List (LazyEnt LS)} (hB : BlkE sofs sofp ρ le ze) :
    ∀ (st st' : GenSf TM) (ze1 ze2 : List (LazyEnt LS)),
      (∀ x ∈ ze, HoonMap.get st.sofp x.o = HoonMap.get sofp x.o) → LabOK st → (∀ x ∈ ze, x.o < st.g.bo) →
      (∀ x ∈ ze, sureEmpty x.sure = false) →
      ze.Pairwise (fun x y => x.o = y.o → HoonMap.get sofp x.o = Option.none) →
      SFR axe ze st ze1 st' → FE axe ze1 ze2 →
      ∃ le', le.mapM (fun e => (fromSureS axe e.sure).bind fun es => lazeEntNe { e with sure := es }) = some le' ∧
        BlkE sofs st'.sofp ρ le' ze2 ∧ Frm ze st st' ∧ (∀ y ∈ ze2, y.o < st'.g.bo) ∧
        ∀ y ∈ ze2, sureEmpty y.sure = false := by
  induction hB with
  | nil =>
    intro st st' ze1 ze2 _ hlab _ _ _ hs hf
    cases hs
    cases hf
    exact ⟨[], rfl, BlkE.nil, ⟨Nat.le_refl _, hlab, fun _ _ _ => rfl, fun _ _ h => h⟩,
      fun y hy => absurd hy List.not_mem_nil, fun y hy => absurd hy List.not_mem_nil⟩
  | @one e x r rs h1 h2 h3 h4 h5 h6 hrest ih =>
    intro st st' ze1 ze2 hag hlab hfr hne hnd hs hf
    have hxn : HoonMap.get st.sofp x.o = Option.none := by rw [hag x List.mem_cons_self]; exact h2
    cases hs with
    | soft hg _ => rw [hxn] at hg; cases hg
    | @keep _ _ r1 _ _ hg hr =>
      cases hf with
      | @cons _ t' _ r2 f1 f2 f3 =>
        obtain ⟨le', eH, B, F, new', ne'⟩ := ih st st' r1 r2 (fun y hy => hag y (List.mem_cons_of_mem _ hy)) hlab
          (fun y hy => hfr y (List.mem_cons_of_mem _ hy)) (fun y hy => hne y (List.mem_cons_of_mem _ hy))
          (List.pairwise_cons.1 hnd).2 hr f3
        obtain ⟨s', eS, nS, lS⟩ := fromSure_rel h5 h6 f1
        have hse : sureEmptyO s' = false := by rw [sureEmptyO_eq nS lS]; exact f2
        have eE : ((fromSureS axe e.sure).bind fun es => lazeEntNe { e with sure := es }) =
            some (⟨e.o, e.way, s'⟩ : LazeEnt LS) := by
          rw [eS]
          show (if sureEmptyO s' = true then Option.none else some (⟨e.o, e.way, s'⟩ : LazeEnt LS)) = _
          rw [hse]; rfl
        have hxlt := hfr x List.mem_cons_self
        have hx' : HoonMap.get st'.sofp x.o = Option.none := F.non x.o hxlt hxn
        refine ⟨⟨e.o, e.way, s'⟩ :: le', ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.mapM_cons, eE, eH]; rfl
        · exact BlkE.one ⟨e.o, e.way, s'⟩ ⟨x.o, x.way, t'⟩ h1 hx' h3 h4 nS lS B
        · exact ⟨F.bo, F.lab, fun lb hl hne' => F.old lb hl (fun y hy => hne' y (List.mem_cons_of_mem _ hy)),
            F.non⟩
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact Nat.lt_of_lt_of_le hxlt F.bo
          · exact new' y hy
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact f2
          · exact ne' y hy
  | @soft e blk c r rs h1 hne0 hms hall hpcs hned hlok hSe hQe hrest ih =>
    intro st st' ze1 ze2 hag hlab hfr hne hnd hs hf
    have hsoft : ∀ x ∈ blk, ∃ p, HoonMap.get st.sofp x.o = some p ∧ p.o = c := fun x hx => by
      obtain ⟨p, hp, hpo⟩ := (hall x hx).1
      exact ⟨p, by rw [hag x (List.mem_append_left _ hx)]; exact hp, hpo⟩
    obtain ⟨hnd1, hnd2, hnd3⟩ := List.pairwise_append.1 hnd
    have hdist : blk.Pairwise (fun x y => x.o ≠ y.o) := hnd1.imp_of_mem (fun {a} {b} ha hb hab e => by
      obtain ⟨p, hp, _⟩ := (hall a ha).1
      rw [hab e] at hp; cases hp)
    obtain ⟨b1, r1, st1, rfl, hr1, F1, hsu, hb1⟩ :=
      sfr_block blk rs st st' ze1 hsoft hlab (fun x hx => hfr x (List.mem_append_left _ hx)) hdist hs
    obtain ⟨d, r2, fd, fr, rfl⟩ := fe_app b1 r1 ze2 hf
    obtain ⟨le', eH, B, F, new', ne'⟩ := ih st1 st' r1 r2
      (fun y hy => by
        rw [F1.old y.o (hfr y (List.mem_append_right _ hy)) (fun x hx e => by
          obtain ⟨p, hp, _⟩ := (hall x hx).1
          rw [hnd3 x hx y hy e] at hp; cases hp)]
        exact hag y (List.mem_append_right _ hy))
      F1.lab (fun y hy => Nat.lt_of_lt_of_le (hfr y (List.mem_append_right _ hy)) F1.bo)
      (fun y hy => hne y (List.mem_append_right _ hy)) hnd2 hr1 fr
    have hne1 : ∀ y ∈ b1, sureEmpty y.sure = false := fun y hy => by
      have : y.sure ∈ blk.map (·.sure) := by rw [← hsu]; exact List.mem_map_of_mem hy
      obtain ⟨x, hx, ex⟩ := List.mem_map.1 this
      rw [← ex]; exact hne x (List.mem_append_left _ hx)
    obtain ⟨g1, g2, g3, g4, g5⟩ := fe_blk b1 d fd hne1
    have hnd_eq : b1.map ndO = blk.map ndO := by
      have := congrArg (List.map fun s : Sure LS => needToOrd s.ned) hsu
      rw [List.map_map, List.map_map] at this
      exact this
    rw [hnd_eq] at g1
    rw [hsu] at g2 g4
    obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil blk hne0
    have hpcs' : Pieces (blk.map ndO) := hpcs
    have hned' : e.sure.ned = blkU (blk.map ndO) := hned
    obtain ⟨a0, a1⟩ := g4 x0.sure (List.mem_map_of_mem hx0)
    have hnone : e.sure.ned = NeedOrd.none → ∀ x ∈ blk, x.sure.ned = Need.none := fun en x hx =>
      ord_eq_none.1 (blkU_none _ hpcs' (by rw [← hned']; exact en) _ (List.mem_map_of_mem hx))
    obtain ⟨lk, eS, kS⟩ := fromSureS_char a0 e.sure
      (fun en => a1 (hnone en x0 hx0))
      (fun en hnil => by
        have : sureEmpty x0.sure = true := by
          unfold sureEmpty
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hnone en x0 hx0, (HoonSet.small_iff _).2 fun a ha => ?_⟩
          have := (hlok a).2 ⟨x0, hx0, ha⟩
          rw [hnil] at this; exact absurd this List.not_mem_nil
        rw [hne x0 (List.mem_append_left _ hx0)] at this; cases this)
      (fun hz => by
        obtain ⟨x, hx, hxz⟩ := (hlok 0).1 hz
        have hm : x.sure ∈ b1.map (·.sure) := by rw [hsu]; exact List.mem_map_of_mem hx
        obtain ⟨y, hy, ey⟩ := List.mem_map.1 hm
        have ey' : y.sure = x.sure := ey
        exact fe_look0 b1 d fd y hy (by rw [ey']; exact hxz))
    have hd_ne : d ≠ [] := by
      intro e0
      have : emb axe (ndO x0) ∈ d.map ndO := by
        rw [g1]; exact List.mem_map_of_mem (List.mem_map_of_mem hx0)
      rw [e0] at this; exact absurd this List.not_mem_nil
    have hD : ∀ y ∈ d, ((∃ p, HoonMap.get st'.sofp y.o = some p ∧ p.o = c) ∧ WayR ρ.mf e.way y.way) ∧
        y.o < st'.g.bo := fun y hy => by
      obtain ⟨_, x, hx, eo, ew⟩ := g3 y hy
      obtain ⟨w1, w2, ⟨q, hq, hqo⟩, z, hz, w4⟩ := hb1 x hx
      refine ⟨⟨⟨q, ?_, hqo⟩, by rw [ew, w4]; exact (hall z hz).2⟩, by rw [eo]; exact Nat.lt_of_lt_of_le w2 F.bo⟩
      rw [eo, F.old x.o w2 (fun z' hz' e' => by have := hfr z' (List.mem_append_right _ hz'); omega)]; exact hq
    have hpD : Pieces (d.map ndO) := by rw [g1]; exact pieces_emb hpcs' axe
    have hnD : (⟨emb axe e.sure.ned, lk⟩ : SureO LS).ned = blkU (d.map ndO) := by
      show emb axe e.sure.ned = _
      rw [g1, hned', emb_blk axe _ hpcs']
    have hlD : ∀ y, y ∈ HoonSet.toList (⟨emb axe e.sure.ned, lk⟩ : SureO LS).lok ↔
        ∃ x ∈ d, y ∈ HoonSet.toList x.sure.lok := fun y => by
      show y ∈ HoonSet.toList lk ↔ _
      rw [kS y, g2 y]
      constructor
      · rintro ⟨a, ha, hy⟩
        obtain ⟨x, hx, hax⟩ := (hlok a).1 ha
        exact ⟨x.sure, List.mem_map_of_mem hx, a, hax, hy⟩
      · rintro ⟨s, hs, a, ha, hy⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
        exact ⟨a, (hlok a).2 ⟨x, hx, ha⟩, hy⟩
    have hse : sureEmptyO (⟨emb axe e.sure.ned, lk⟩ : SureO LS) = false :=
      soft_nemp hd_ne (fun y hy => (g3 y hy).1) hpD hnD hlD
    have eE : ((fromSureS axe e.sure).bind fun es => lazeEntNe { e with sure := es }) =
        some (⟨e.o, e.way, ⟨emb axe e.sure.ned, lk⟩⟩ : LazeEnt LS) := by
      rw [eS]
      show (if sureEmptyO (⟨emb axe e.sure.ned, lk⟩ : SureO LS) = true then Option.none
        else some (⟨e.o, e.way, ⟨emb axe e.sure.ned, lk⟩⟩ : LazeEnt LS)) = _
      rw [hse]; rfl
    refine ⟨⟨e.o, e.way, ⟨emb axe e.sure.ned, lk⟩⟩ :: le', ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.mapM_cons, eE, eH]; rfl
    · have hQD : ∀ y ∈ d, LkQs y.sure ∧ LkDs (⟨emb axe e.sure.ned, lk⟩ : SureO LS) y.sure := fun y hy => by
        obtain ⟨x1, hx1, en, el⟩ := g5 y hy
        have hm : x1.sure ∈ blk.map (·.sure) := by rw [← hsu]; exact List.mem_map_of_mem hx1
        obtain ⟨x, hx, ex⟩ := List.mem_map.1 hm
        have ex' : x.sure = x1.sure := ex
        rw [← ex'] at en el
        obtain ⟨hq, hdc⟩ := hQe x hx
        refine ⟨?_, ?_⟩
        · unfold LkQs
          rcases hq with hq | hq
          · refine Or.inl (ord_eq_none.1 ?_)
            rw [hq] at en; exact en.trans (emb_none axe)
          · refine Or.inr (List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_)
            obtain ⟨a', ha', _⟩ := (el a).1 ha
            rw [hq] at ha'; cases ha'
        · intro u hu w hw huw
          exact (el w).2 (dc_emb a0 hdc
            (fun a ha => by have := (hSe a ((hlok a).2 ⟨x, hx, ha⟩)).1; omega)
            (fun b hb => by have := (hSe b hb).1; omega) ((el u).1 hu) ((kS w).1 hw) huw)
      exact BlkE.soft ⟨e.o, e.way, ⟨emb axe e.sure.ned, lk⟩⟩ d c h1 hd_ne hms (fun y hy => (hD y hy).1) hpD hnD
        hlD (lkS_emb a0 hSe kS) hQD B
    · refine ⟨Nat.le_trans F1.bo F.bo, F.lab, fun lb hl hne' => ?_, fun lb hl hn => ?_⟩
      · rw [F.old lb (Nat.lt_of_lt_of_le hl F1.bo) (fun y hy => hne' y (List.mem_append_right _ hy))]
        exact F1.old lb hl (fun y hy => hne' y (List.mem_append_left _ hy))
      · exact F.non lb (Nat.lt_of_lt_of_le hl F1.bo) (F1.non lb hl hn)
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact (hD y hy).2
      · exact new' y hy
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact (g3 y hy).1
      · exact ne' y hy

/-- **The arm `+laze-from` against `+soft-from` with `+from`: the step law of the relation by blocks.**  Where
`+soft-from` and then `+from` answer on a lazy need related by blocks to a `laze`, `+laze-from` answers on the
`laze`, and the results are related by blocks in the state behind, under the same renamings.  The premises beside
the relation: every soft label is below `bo-gen`, every label of an entry is, no entry is empty, and a soft label
is the label of one entry only.  Handed back: the frame of the labels, the labels of the result below `bo-gen`, no
entry of the result empty. -/
theorem from_rel {sofs : LS} {ρ : Rens} {axe : Nat} {l : Laze LS} {z z1 z2 : Lazy LS} {st st' : GenSf TM}
    (hR : RelB sofs st.sofp ρ l z) (hlab : LabOK st) (hfr : ∀ x ∈ z.ents, x.o < st.g.bo)
    (hne : ∀ x ∈ z.ents, sureEmpty x.sure = false)
    (hnd : z.ents.Pairwise (fun x y => x.o = y.o → HoonMap.get st.sofp x.o = Option.none))
    (h1 : softFrom axe z st = some (z1, st')) (h2 : fromL axe z1 = some z2) :
    ∃ l', lazeFrom axe l = some l' ∧ RelB sofs st'.sofp ρ l' z2 ∧ Frm z.ents st st' ∧
      (∀ y ∈ z2.ents, y.o < st'.g.bo) ∧ ∀ y ∈ z2.ents, sureEmpty y.sure = false := by
  obtain ⟨hs, hS⟩ := sfr_of_softFrom h1
  unfold fromL at h2
  obtain ⟨t', f1, h2⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨es, f2, h2⟩ := Option.map_eq_some_iff.1 h2
  subst h2
  rw [hs] at f1
  obtain ⟨s', eS, nS, lS⟩ := fromSure_rel hR.ned hR.lok f1
  obtain ⟨le', eH, B, F, new', ne'⟩ := from_ents hR.ents st st' z1.ents es (fun _ _ => rfl) hlab hfr hne hnd hS
    (fe_of_ents axe _ _ f2)
  refine ⟨⟨s', le'⟩, ?_, ⟨nS, lS, B⟩, F, new', ne'⟩
  unfold lazeFrom
  rw [eS]
  show (l.ents.mapM fun e => (fromSureS axe e.sure).bind fun es => lazeEntNe { e with sure := es }).map
    (fun ents => (⟨s', ents⟩ : Laze LS)) = _
  rw [eH]; rfl

end Drv
end Formalization.SkaModel.RunSpec
