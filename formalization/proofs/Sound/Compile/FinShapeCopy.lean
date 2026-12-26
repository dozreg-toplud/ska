import proofs.Sound.Compile.FinShapeFrom
import proofs.Sound.Run.RunNeed
import proofs.Sound.Run.RunMerge
import proofs.Total.RetCopy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The arm `+laze-copy` against `+copy-lazy`

The step law of the relation by blocks (`RelB` of `FinShapeBlocks.lean`) for the union of two needs of one noun:
where `+copy-lazy` (reading `sofp.gen`) answers on two lazy needs related by blocks to two `laze`s, `+laze-copy`
answers on the `laze`s, and the results are related by blocks (`copy_rel`).

* `copyR_ord`, `copyNeed_ord`: the need that `+copy-need-make-ops` makes of two needs with normal shapes has the
  shape `+uni-need-ord` makes of their shapes.  (Without the normal form it is false: `uniOrd` gives `this` for
  two `%both` of `%none`s that differ, `+copy-need-make-ops` a `%both`.)
* `last_rel`, `has_rel`: under a renaming of the blocks that is one to one, an entry that is not soft has its
  counterpart in the other `laze` exactly where its block has one in the other lazy need, and the counterparts are
  related.
* `merge_rel`: the `spin` of `+copy-lazy` over the entries of the first need; `filter_rel`: the `skip` over the
  entries of the second.

Premises beside the relation: the renamings of the blocks and of the forks are one to one (`Ren1`), and the
shapes of the two `laze`s are normal (`NormO`).  `+copy-lazy` does not touch `sofp.gen` nor `bo-gen`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Formalization.SkaModel.Raw.RawStGenCheck (TM)
open Lazy

/-! ## `+copy-need-make-ops` on shapes -/

/-- **The shape of the need that `+copy-need-make-ops` makes** of two needs with normal shapes is the shape that
`+uni-need-ord` makes of their shapes. -/
theorem copyR_ord {l r n : Need} (h : CopyR l r n) :
    NormO (needToOrd l) → NormO (needToOrd r) → needToOrd n = uniOrd (needToOrd l) (needToOrd r) := by
  induction h with
  | noneL r => intro _ _; exact (uni_none_l _).symm
  | noneR l => intro _ _; exact (uni_none_r _).symm
  | @laxlax gl rl gr rr hl tl hr tr a b _ _ iha ihb =>
    intro nl nr
    have nl' : NormO (needToOrd hl) ∧ NormO (needToOrd tl) := nl
    have nr' : NormO (needToOrd hr) ∧ NormO (needToOrd tr) := nr
    have ea := iha nl'.1 nr'.1
    have eb := ihb nl'.2 nr'.2
    show NeedOrd.lax (needToOrd a) (needToOrd b) =
      uniOrd (NeedOrd.lax (needToOrd hl) (needToOrd tl)) (NeedOrd.lax (needToOrd hr) (needToOrd tr))
    rw [ea, eb]
    by_cases e : NeedOrd.lax (needToOrd hl) (needToOrd tl) = NeedOrd.lax (needToOrd hr) (needToOrd tr)
    · injection e with e1 e2
      rw [← e1, ← e2]; simp only [uni_same]
    · rw [uni_lax_lax e]
  | swap _ ih => intro nl nr; rw [uniOrd_comm]; exact ih nr nl
  | laxthis gl rl hl tl x => intro _ _; exact (uni_lax_this _ _).symm
  | laxboth gl rl hl tl x h t => intro _ _; exact (uni_lax_both _ _ _ _).symm
  | @laxpair gl rl hl tl p q a b _ _ iha ihb =>
    intro nl nr
    have nl' : NormO (needToOrd hl) ∧ NormO (needToOrd tl) := nl
    have nr' : ¬(needToOrd p = NeedOrd.none ∧ needToOrd q = NeedOrd.none) ∧ NormO (needToOrd p) ∧
        NormO (needToOrd q) := nr
    have ea := iha nl'.1 nr'.2.1
    have eb := ihb nl'.2 nr'.2.2
    show NeedOrd.pair (needToOrd a) (needToOrd b) =
      uniOrd (NeedOrd.lax (needToOrd hl) (needToOrd tl)) (NeedOrd.pair (needToOrd p) (needToOrd q))
    rw [uni_lax_pair, ea, eb, cons_pair_of]
    intro ⟨e1, e2⟩
    exact nr'.1 ⟨(uni_eq_none nl'.1 nr'.2.1 e1).2, (uni_eq_none nl'.2 nr'.2.2 e2).2⟩
  | thisthis rl rr => intro _ _; exact (uni_same _).symm
  | thisboth rl x h t => intro _ _; exact (uni_this_both _ _).symm
  | thispair rl x p q => intro _ _; exact (uni_this_pair _ _).symm
  | boththis x h t rr => intro _ _; exact (uni_both_this _ _).symm
  | pairthis p q rr x => intro _ _; exact (uni_pair_this _ _).symm
  | @bothboth rl x hl tl hr tr a b _ _ iha ihb =>
    intro nl nr
    have nl' : NormO (needToOrd hl) ∧ NormO (needToOrd tl) := nl
    have nr' : NormO (needToOrd hr) ∧ NormO (needToOrd tr) := nr
    have ea := iha nl'.1 nr'.1
    have eb := ihb nl'.2 nr'.2
    show NeedOrd.both (needToOrd a) (needToOrd b) =
      uniOrd (NeedOrd.both (needToOrd hl) (needToOrd tl)) (NeedOrd.both (needToOrd hr) (needToOrd tr))
    rw [ea, eb]
    by_cases e : NeedOrd.both (needToOrd hl) (needToOrd tl) = NeedOrd.both (needToOrd hr) (needToOrd tr)
    · injection e with e1 e2
      rw [← e1, ← e2]; simp only [uni_same]
    · rw [uni_both_both e, uniBoth_of]
      intro ⟨e1, e2⟩
      obtain ⟨a1, a2⟩ := uni_eq_none nl'.1 nr'.1 e1
      obtain ⟨b1, b2⟩ := uni_eq_none nl'.2 nr'.2 e2
      exact e (by rw [a1, a2, b1, b2])
  | @bothpair rl x hl tl p q a b _ _ iha ihb =>
    intro nl nr
    have nl' : NormO (needToOrd hl) ∧ NormO (needToOrd tl) := nl
    have nr' : ¬(needToOrd p = NeedOrd.none ∧ needToOrd q = NeedOrd.none) ∧ NormO (needToOrd p) ∧
        NormO (needToOrd q) := nr
    have ea := iha nl'.1 nr'.2.1
    have eb := ihb nl'.2 nr'.2.2
    show NeedOrd.both (needToOrd a) (needToOrd b) =
      uniOrd (NeedOrd.both (needToOrd hl) (needToOrd tl)) (NeedOrd.pair (needToOrd p) (needToOrd q))
    rw [uni_both_pair, ea, eb, uniBoth_of]
    intro ⟨e1, e2⟩
    exact nr'.1 ⟨(uni_eq_none nl'.1 nr'.2.1 e1).2, (uni_eq_none nl'.2 nr'.2.2 e2).2⟩
  | @pairpair pl ql pr qr a b _ _ iha ihb =>
    intro nl nr
    have nl' : ¬(needToOrd pl = NeedOrd.none ∧ needToOrd ql = NeedOrd.none) ∧ NormO (needToOrd pl) ∧
        NormO (needToOrd ql) := nl
    have nr' : ¬(needToOrd pr = NeedOrd.none ∧ needToOrd qr = NeedOrd.none) ∧ NormO (needToOrd pr) ∧
        NormO (needToOrd qr) := nr
    have ea := iha nl'.2.1 nr'.2.1
    have eb := ihb nl'.2.2 nr'.2.2
    rw [ord_consNeed, ea, eb]
    show consOrd _ _ =
      uniOrd (NeedOrd.pair (needToOrd pl) (needToOrd ql)) (NeedOrd.pair (needToOrd pr) (needToOrd qr))
    by_cases e : NeedOrd.pair (needToOrd pl) (needToOrd ql) = NeedOrd.pair (needToOrd pr) (needToOrd qr)
    · injection e with e1 e2
      rw [← e1, ← e2]; simp only [uni_same]
      exact cons_pair_of nl'.1
    · rw [uni_pair_pair e]
  | @pairboth pl ql x h t a b _ _ iha ihb =>
    intro nl nr
    have nl' : ¬(needToOrd pl = NeedOrd.none ∧ needToOrd ql = NeedOrd.none) ∧ NormO (needToOrd pl) ∧
        NormO (needToOrd ql) := nl
    have nr' : NormO (needToOrd h) ∧ NormO (needToOrd t) := nr
    have ea := iha nl'.2.1 nr'.1
    have eb := ihb nl'.2.2 nr'.2
    show NeedOrd.both (needToOrd a) (needToOrd b) =
      uniOrd (NeedOrd.pair (needToOrd pl) (needToOrd ql)) (NeedOrd.both (needToOrd h) (needToOrd t))
    rw [uni_pair_both, ea, eb, uniBoth_of]
    intro ⟨e1, e2⟩
    exact nl'.1 ⟨(uni_eq_none nl'.2.1 nr'.1 e1).1, (uni_eq_none nl'.2.2 nr'.2 e2).1⟩

/-- `+copy-need-make-ops` read on shapes: the shape of the need, and `bo-gen` stays. -/
theorem copyNeed_ord {l r n : Need} {ops ops' : List Pole} {g g' : Comp.Gen TM}
    (h : copyNeed l r ops g = some ((n, ops'), g')) (hl : NormO (needToOrd l)) (hr : NormO (needToOrd r)) :
    needToOrd n = uniOrd (needToOrd l) (needToOrd r) ∧ g'.bo = g.bo := by
  refine ⟨copyR_ord (copyNeed_rel l r ops g g' n ops' h) hl hr, ?_⟩
  obtain ⟨a, s', e, ⟨k, _, rfl⟩, _⟩ := copyNeed_keeps l r ops g
  rw [h] at e
  cases e
  rfl

theorem setEq_uni {a b a' b' : LS} (h1 : SetEq a a') (h2 : SetEq b b') :
    SetEq (HoonSet.uni a b) (HoonSet.uni a' b') :=
  fun y => by rw [HoonSet.mem_uni, HoonSet.mem_uni, h1 y, h2 y]

/-! ## The relation by blocks: lists -/

theorem BlkE.append {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {a a' : List (LazeEnt LS)}
    {b b' : List (LazyEnt LS)} (h : BlkE sofs sofp ρ a b) (h' : BlkE sofs sofp ρ a' b') :
    BlkE sofs sofp ρ (a ++ a') (b ++ b') := by
  induction h with
  | nil => exact h'
  | one e x h1 h2 h3 h4 h5 h6 _ ih => exact BlkE.one e x h1 h2 h3 h4 h5 h6 ih
  | soft e blk c h1 h2 h3 h4 h5 h6 h7 h8 h9 _ ih =>
    rw [List.append_assoc]
    exact BlkE.soft e blk c h1 h2 h3 h4 h5 h6 h7 h8 h9 ih

theorem BlkE.isEmpty {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {a : List (LazeEnt LS)}
    {b : List (LazyEnt LS)} (h : BlkE sofs sofp ρ a b) : a.isEmpty = b.isEmpty := by
  cases h with
  | nil => rfl
  | one e x _ _ _ _ _ _ _ => rfl
  | soft e blk c _ hne _ _ _ _ _ _ _ _ =>
    cases blk with
    | nil => exact absurd rfl hne
    | cons y t => rfl

/-- The ways under a renaming of the forks that is one to one: one way of the lazy need, one way of the `laze`. -/
theorem wayR_inj {R : Nat → Nat → Prop} (hR : Ren1 R) {w v : LazyWay} (h : WayR R w v) :
    ∀ w', WayR R w' v → w = w' := by
  unfold WayR at h ⊢
  induction h with
  | nil => intro w' h'; cases h'; rfl
  | @cons a b l l' hab _ ih =>
    intro w' h'
    cases h' with
    | @cons a' _ l2 _ hab' ht =>
      have : a = a' := Prod.ext (hR.inj hab.1 hab'.1) (hab.2.trans hab'.2.symm)
      rw [this, ih _ ht]

/-- Two entries related as one entry that is not soft. -/
def OneR (sofs : LS) (sofp : TM SoftPart) (ρ : Rens) (e : LazeEnt LS) (x : LazyEnt LS) : Prop :=
  sofsHas sofs e.o = false ∧ HoonMap.get sofp x.o = Option.none ∧ ρ.mo e.o x.o ∧ WayR ρ.mf e.way x.way ∧
    e.sure.ned = needToOrd x.sure.ned ∧ SetEq e.sure.lok x.sure.lok

/-- **The counterparts**: for an identifier that is not soft and the block it is renamed to, the last entry of the
`laze` with the identifier and the last entry of the lazy need at the block are both none, or are related. -/
theorem last_rel {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} (hmo : Ren1 ρ.mo) {i k : Nat}
    (hi : sofsHas sofs i = false) (hk : HoonMap.get sofp k = Option.none) (hik : ρ.mo i k)
    {A : List (LazeEnt LS)} {B : List (LazyEnt LS)} (h : BlkE sofs sofp ρ A B) :
    (lastE A i = Option.none ∧ (B.filter fun x => x.o == k).getLast? = Option.none) ∨
    ∃ m xm, lastE A i = some m ∧ (B.filter fun x => x.o == k).getLast? = some xm ∧ OneR sofs sofp ρ m xm ∧
      m.o = i ∧ xm.o = k := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | one e x h1 h2 h3 h4 h5 h6 _ ih =>
    have hiff : e.o = i ↔ x.o = k :=
      ⟨fun ei => hmo.fn (by rw [← ei]; exact h3) hik, fun xk => hmo.inj (by rw [← xk]; exact h3) hik⟩
    unfold lastE at ih ⊢
    rw [List.filter_cons, List.filter_cons]
    by_cases hx : x.o = k
    · have he := hiff.2 hx
      rw [ite_eq_left (beq_iff_eq.2 he), ite_eq_left (beq_iff_eq.2 hx), List.getLast?_cons, List.getLast?_cons]
      rcases ih with ⟨a1, a2⟩ | ⟨m, xm, a1, a2, a3⟩
      · rw [a1, a2]; exact Or.inr ⟨e, x, rfl, rfl, ⟨h1, h2, h3, h4, h5, h6⟩, he, hx⟩
      · rw [a1, a2]; exact Or.inr ⟨m, xm, rfl, rfl, a3⟩
    · have he : ¬ e.o = i := fun ei => hx (hiff.1 ei)
      rw [ite_eq_right (fun hb => he (beq_iff_eq.1 hb)), ite_eq_right (fun hb => hx (beq_iff_eq.1 hb))]
      exact ih
  | soft e blk c h1 hne hms hall hpcs hned hlok _ _ _ ih =>
    have he : ¬ e.o = i := fun ei => by rw [ei, hi] at h1; cases h1
    have hblk : (blk.filter fun x => x.o == k) = [] := List.filter_eq_nil_iff.2 (fun x hx hb => by
      obtain ⟨p, hp, _⟩ := (hall x hx).1
      rw [beq_iff_eq.1 hb, hk] at hp; cases hp)
    unfold lastE at ih ⊢
    rw [List.filter_cons, ite_eq_right (fun hb => he (beq_iff_eq.1 hb)), List.filter_append, hblk, List.nil_append]
    exact ih

/-- An identifier that is not soft is in the `laze` exactly where its block is in the lazy need. -/
theorem has_rel {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} (hmo : Ren1 ρ.mo) {i k : Nat}
    (hi : sofsHas sofs i = false) (hk : HoonMap.get sofp k = Option.none) (hik : ρ.mo i k)
    {A : List (LazeEnt LS)} {B : List (LazyEnt LS)} (h : BlkE sofs sofp ρ A B) :
    (∃ a ∈ A, a.o = i) ↔ (∃ b ∈ B, b.o = k) := by
  induction h with
  | nil =>
    exact ⟨fun ⟨a, ha, _⟩ => absurd ha List.not_mem_nil, fun ⟨b, hb, _⟩ => absurd hb List.not_mem_nil⟩
  | one e x h1 h2 h3 h4 h5 h6 _ ih =>
    have hiff : e.o = i ↔ x.o = k :=
      ⟨fun ei => hmo.fn (by rw [← ei]; exact h3) hik, fun xk => hmo.inj (by rw [← xk]; exact h3) hik⟩
    constructor
    · rintro ⟨a, ha, hai⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨x, List.mem_cons_self, hiff.1 hai⟩
      · obtain ⟨b, hb, hbk⟩ := ih.1 ⟨a, ha, hai⟩
        exact ⟨b, List.mem_cons_of_mem _ hb, hbk⟩
    · rintro ⟨b, hb, hbk⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨e, List.mem_cons_self, hiff.2 hbk⟩
      · obtain ⟨a, ha, hai⟩ := ih.2 ⟨b, hb, hbk⟩
        exact ⟨a, List.mem_cons_of_mem _ ha, hai⟩
  | soft e blk c h1 hne hms hall hpcs hned hlok _ _ _ ih =>
    constructor
    · rintro ⟨a, ha, hai⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · rw [hai, hi] at h1; cases h1
      · obtain ⟨b, hb, hbk⟩ := ih.1 ⟨a, ha, hai⟩
        exact ⟨b, List.mem_append_right _ hb, hbk⟩
    · rintro ⟨b, hb, hbk⟩
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨p, hp, _⟩ := (hall b hb).1
        rw [hbk, hk] at hp; cases hp
      · obtain ⟨a, ha, hai⟩ := ih.2 ⟨b, hb, hbk⟩
        exact ⟨a, List.mem_cons_of_mem _ ha, hai⟩

/-! ## The gates of `+copy-lazy`, read backward -/

theorem mergeEntS_inv {idx : TM (LazyEnt LS)} {x x' : LazyEnt LS} {st st' : GenSf TM}
    (h : mergeEntS idx x st = some (x', st')) :
    (HoonMap.get idx x.o = Option.none ∧ x' = x ∧ st' = st) ∨
    (∃ m g1, HoonMap.get idx x.o = some m ∧ HoonMap.get st.sofp x.o = Option.none ∧
      mergeEnt idx x st.g = some (x', g1) ∧ st' = { st with g := g1 }) := by
  unfold mergeEntS at h
  cases hg : HoonMap.get idx x.o with
  | none =>
    rw [hg] at h
    have h' : some (x, st) = some (x', st') := h
    cases h'; exact Or.inl ⟨rfl, rfl, rfl⟩
  | some m =>
    rw [hg] at h
    obtain ⟨sof, s1, h1, h⟩ := bind_some h
    have h1' : some (HoonMap.get st.sofp x.o, st) = some (sof, s1) := h1
    cases h1'
    cases hs : HoonMap.get st.sofp x.o with
    | some p =>
      rw [hs] at h
      have h' : (Option.none : Option (LazyEnt LS × GenSf TM)) = some (x', st') := h
      cases h'
    | none =>
      rw [hs] at h
      have h' : liftS (mergeEnt idx x) st = some (x', st') := h
      obtain ⟨g1, e1, rfl⟩ := liftS_inv h'
      exact Or.inr ⟨m, g1, rfl, rfl, e1, rfl⟩

theorem mergeEnt_inv {idx : TM (LazyEnt LS)} {x x' m : LazyEnt LS} {g g' : Comp.Gen TM}
    (hg : HoonMap.get idx x.o = some m) (h : mergeEnt idx x g = some (x', g')) :
    x.way = m.way ∧ ∃ ned ops gC, copyNeed x.sure.ned m.sure.ned [] g = some ((ned, ops), gC) ∧ g'.bo = gC.bo ∧
      sureEmpty (⟨ned, HoonSet.uni x.sure.lok m.sure.lok⟩ : Sure LS) = false ∧
      x' = ⟨x.o, x.way, ⟨ned, HoonSet.uni x.sure.lok m.sure.lok⟩⟩ := by
  unfold mergeEnt at h
  rw [hg] at h
  dsimp only at h
  by_cases hw : x.way ≠ m.way
  · rw [ite_eq_left hw] at h
    have h' : (Option.none : Option (LazyEnt LS × Comp.Gen TM)) = some (x', g') := h
    cases h'
  · rw [ite_eq_right hw] at h
    obtain ⟨⟨ned, ops⟩, gC, e1, h⟩ := bindC_some h
    obtain ⟨u, g2, e2, h⟩ := bindC_some h
    have h' : (entNe (⟨x.o, x.way, ⟨ned, HoonSet.uni x.sure.lok m.sure.lok⟩⟩ : LazyEnt LS)).map
        (fun e' => (e', g2)) = some (x', g') := h
    obtain ⟨e', e3, e4⟩ := Option.map_eq_some_iff.1 h'
    cases e4
    have e3' : (if sureEmpty (⟨ned, HoonSet.uni x.sure.lok m.sure.lok⟩ : Sure LS) = true then Option.none
        else some (⟨x.o, x.way, ⟨ned, HoonSet.uni x.sure.lok m.sure.lok⟩⟩ : LazyEnt LS)) = some x' := e3
    by_cases hs : sureEmpty (⟨ned, HoonSet.uni x.sure.lok m.sure.lok⟩ : Sure LS) = true
    · rw [ite_eq_left hs] at e3'; cases e3'
    · rw [ite_eq_right hs] at e3'
      cases e3'
      exact ⟨Classical.not_not.1 hw, ned, ops, gC, e1, addOps_bo e2, by simpa using hs, rfl⟩

/-- A block of soft labels under the `spin` of `+copy-lazy`: no label of it is in the index, and it stays. -/
theorem mergeEntsS_soft {idx : TM (LazyEnt LS)} : ∀ (blk rs : List (LazyEnt LS)) (st st' : GenSf TM)
    (B' : List (LazyEnt LS)), (∀ b ∈ blk, ∃ p, HoonMap.get st.sofp b.o = some p) →
    mergeEntsS idx (blk ++ rs) st = some (B', st') →
    (∀ b ∈ blk, HoonMap.get idx b.o = Option.none) ∧ ∃ r', B' = blk ++ r' ∧ mergeEntsS idx rs st = some (r', st')
  | [], rs, st, st', B', _, h => ⟨fun b hb => absurd hb List.not_mem_nil, B', rfl, h⟩
  | x :: blk, rs, st, st', B', hs, h => by
    have h' : mergeEntsS idx (x :: (blk ++ rs)) st = some (B', st') := h
    unfold mergeEntsS at h'
    obtain ⟨x', s1, e1, h'⟩ := bind_some h'
    obtain ⟨r', s2, e2, h'⟩ := bind_some h'
    have h'' : some (x' :: r', s2) = some (B', st') := h'
    cases h''
    obtain ⟨p, hp⟩ := hs x List.mem_cons_self
    rcases mergeEntS_inv e1 with ⟨hg, rfl, rfl⟩ | ⟨m, g1, _, hn, _, _⟩
    · obtain ⟨i1, r2, rfl, i3⟩ := mergeEntsS_soft blk rs _ _ r' (fun b hb => hs b (List.mem_cons_of_mem _ hb)) e2
      refine ⟨fun b hb => ?_, r2, rfl, i3⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hg
      · exact i1 b hb
    · rw [hp] at hn; cases hn

theorem index_get (B2 : List (LazyEnt LS)) (k : Nat) :
    HoonMap.get (index (Map := TM) (fun e : LazyEnt LS => e.o) B2) k = (B2.filter fun y => y.o == k).getLast? := by
  unfold index
  rw [get_index, HoonMap.get_empty]
  cases (B2.filter fun y => y.o == k).getLast? <;> rfl

theorem index_has {B2 : List (LazyEnt LS)} {b : LazyEnt LS} (hb : b ∈ B2) :
    HoonMap.get (index (Map := TM) (fun e : LazyEnt LS => e.o) B2) b.o ≠ Option.none := by
  rw [index_get]
  have hm : b ∈ B2.filter (fun e => e.o == b.o) := List.mem_filter.2 ⟨hb, beq_self_eq_true _⟩
  intro hl
  rw [List.getLast?_eq_none_iff] at hl
  rw [hl] at hm; exact absurd hm List.not_mem_nil

/-! ## The `spin` over the entries of the first need -/

set_option maxHeartbeats 1600000 in
/-- **The `spin` of `+copy-lazy` keeps the relation by blocks**: an entry that is not soft is united with its
counterpart on both sides or kept on both, a block of soft labels is kept as its one entry of the `laze` is. -/
theorem merge_rel {sofs : LS} {ρ : Rens} (hmo : Ren1 ρ.mo) (hmf : Ren1 ρ.mf) {sofp : TM SoftPart}
    {A2 : List (LazeEnt LS)} {B2 : List (LazyEnt LS)} (hS : BlkE sofs sofp ρ A2 B2)
    (hN2 : ∀ e ∈ A2, NormO e.sure.ned) {A : List (LazeEnt LS)} {B : List (LazyEnt LS)}
    (hB : BlkE sofs sofp ρ A B) :
    ∀ (st st' : GenSf TM) (B' : List (LazyEnt LS)), st.sofp = sofp → (∀ e ∈ A, NormO e.sure.ned) →
      mergeEntsS (index (Map := TM) (fun e : LazyEnt LS => e.o) B2) B st = some (B', st') →
      ∃ A', A.mapM (lazeMergeEnt sofs A2) = some A' ∧ BlkE sofs sofp ρ A' B' ∧ st'.sofp = sofp ∧
        st'.soft = st.soft ∧ st'.g.bo = st.g.bo ∧
        (∀ b ∈ B, HoonMap.get (index (Map := TM) (fun e : LazyEnt LS => e.o) B2) b.o ≠ Option.none →
          HoonMap.get sofp b.o = Option.none) ∧
        ∀ y ∈ B', (∃ b ∈ B, y.o = b.o) ∧ (sureEmpty y.sure = false ∨ y ∈ B) := by
  induction hB with
  | nil =>
    intro st st' B' hst _ hrun
    have h' : some (([] : List (LazyEnt LS)), st) = some (B', st') := hrun
    cases h'
    exact ⟨[], rfl, BlkE.nil, hst, rfl, rfl, fun b hb => absurd hb List.not_mem_nil,
      fun y hy => absurd hy List.not_mem_nil⟩
  | @one e x r rs h1 h2 h3 h4 h5 h6 hrest ih =>
    intro st st' B' hst hN hrun
    unfold mergeEntsS at hrun
    obtain ⟨x', s1, e1, hrun⟩ := bind_some hrun
    obtain ⟨r', s2, e2, hrun⟩ := bind_some hrun
    have hrun' : some (x' :: r', s2) = some (B', st') := hrun
    cases hrun'
    have hNr : ∀ e ∈ r, NormO e.sure.ned := fun y hy => hN y (List.mem_cons_of_mem _ hy)
    rcases last_rel hmo h1 h2 h3 hS with ⟨a1, a2⟩ | ⟨m, xm, a1, a2, a3, a4, a5⟩
    · -- no counterpart
      rcases mergeEntS_inv e1 with ⟨_, rfl, rfl⟩ | ⟨m, g1, hg, _, _, _⟩
      · obtain ⟨A', eA, BA, f1, f2, f3, f4, f5⟩ := ih _ _ r' hst hNr e2
        have eM : lazeMergeEnt sofs A2 e = some e := by
          unfold lazeMergeEnt
          rw [ite_eq_right (by rw [h1]; exact Bool.false_ne_true), a1]
        refine ⟨e :: A', ?_, BlkE.one e _ h1 h2 h3 h4 h5 h6 BA, f1, f2, f3, fun b hb hne => ?_, fun y hy => ?_⟩
        · rw [List.mapM_cons, eM, eA]; rfl
        · rcases List.mem_cons.1 hb with rfl | hb
          · exact h2
          · exact f4 b hb hne
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨⟨_, List.mem_cons_self, rfl⟩, Or.inr List.mem_cons_self⟩
          · obtain ⟨⟨b, hb, eb⟩, hh⟩ := f5 y hy
            exact ⟨⟨b, List.mem_cons_of_mem _ hb, eb⟩, hh.imp id (List.mem_cons_of_mem _)⟩
      · rw [index_get, a2] at hg; cases hg
    · -- a counterpart
      rcases mergeEntS_inv e1 with ⟨hg, _, _⟩ | ⟨m', g1, hg, hsx, eM, rfl⟩
      · rw [index_get, a2] at hg; cases hg
      · have em : xm = m' := by rw [index_get, a2] at hg; exact Option.some.inj hg
        subst em
        obtain ⟨hw, ned, ops, gC, eC, hbo, hse, rfl⟩ := mergeEnt_inv hg eM
        obtain ⟨o1, o2, o3, o4, o5, o6⟩ := a3
        have hmA : m ∈ A2 := by
          have a1' := a1
          unfold lastE at a1'
          exact (List.mem_filter.1 (List.mem_of_getLast? a1')).1
        obtain ⟨eo, ebo⟩ := copyNeed_ord eC (by rw [← h5]; exact hN e List.mem_cons_self)
          (by rw [← o5]; exact hN2 m hmA)
        rw [← hw] at o4
        have ew : e.way = m.way := wayR_inj hmf h4 _ o4
        have nU : (⟨uniOrd e.sure.ned m.sure.ned, HoonSet.uni e.sure.lok m.sure.lok⟩ : SureO LS).ned =
            needToOrd ned := by
          show uniOrd e.sure.ned m.sure.ned = _
          rw [eo, h5, o5]
        have lU : SetEq (HoonSet.uni e.sure.lok m.sure.lok) (HoonSet.uni x.sure.lok xm.sure.lok) :=
          setEq_uni h6 o6
        have hsU : sureEmptyO (⟨uniOrd e.sure.ned m.sure.ned, HoonSet.uni e.sure.lok m.sure.lok⟩ : SureO LS) =
            false := by
          rw [sureEmptyO_eq (t := (⟨ned, HoonSet.uni x.sure.lok xm.sure.lok⟩ : Sure LS)) nU lU]; exact hse
        have eMg : lazeMergeEnt sofs A2 e = some (⟨e.o, e.way,
            ⟨uniOrd e.sure.ned m.sure.ned, HoonSet.uni e.sure.lok m.sure.lok⟩⟩ : LazeEnt LS) := by
          unfold lazeMergeEnt
          rw [ite_eq_right (by rw [h1]; exact Bool.false_ne_true), a1]
          show (if e.way ≠ m.way then Option.none else lazeEntNe (⟨e.o, e.way,
            ⟨uniOrd e.sure.ned m.sure.ned, HoonSet.uni e.sure.lok m.sure.lok⟩⟩ : LazeEnt LS)) = _
          rw [ite_eq_right (fun hne => hne ew)]
          show (if sureEmptyO (⟨uniOrd e.sure.ned m.sure.ned, HoonSet.uni e.sure.lok m.sure.lok⟩ : SureO LS) = true
            then Option.none else some (⟨e.o, e.way,
              ⟨uniOrd e.sure.ned m.sure.ned, HoonSet.uni e.sure.lok m.sure.lok⟩⟩ : LazeEnt LS)) = _
          rw [hsU]; rfl
        obtain ⟨A', eA, BA, f1, f2, f3, f4, f5⟩ := ih ({ st with g := g1 }) st' r' hst hNr e2
        have f3' : st'.g.bo = g1.bo := f3
        refine ⟨(⟨e.o, e.way, ⟨uniOrd e.sure.ned m.sure.ned, HoonSet.uni e.sure.lok m.sure.lok⟩⟩ : LazeEnt LS) :: A',
          ?_, BlkE.one (⟨e.o, e.way, ⟨uniOrd e.sure.ned m.sure.ned, HoonSet.uni e.sure.lok m.sure.lok⟩⟩ : LazeEnt LS)
            (⟨x.o, x.way, ⟨ned, HoonSet.uni x.sure.lok xm.sure.lok⟩⟩ : LazyEnt LS) h1 h2 h3 h4 nU lU BA,
          f1, f2, by rw [f3', hbo, ebo],
          fun b hb hne => ?_, fun y hy => ?_⟩
        · rw [List.mapM_cons, eMg, eA]; rfl
        · rcases List.mem_cons.1 hb with rfl | hb
          · exact h2
          · exact f4 b hb hne
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨⟨x, List.mem_cons_self, rfl⟩, Or.inl hse⟩
          · obtain ⟨⟨b, hb, eb⟩, hh⟩ := f5 y hy
            exact ⟨⟨b, List.mem_cons_of_mem _ hb, eb⟩, hh.imp id (List.mem_cons_of_mem _)⟩
  | @soft e blk c r rs g1 g2 g3 g4 g5 g6 g7 g8 g9 hrest ih =>
    intro st st' B' hst hN hrun
    obtain ⟨i1, r', rfl, e2⟩ := mergeEntsS_soft blk rs st st' B' (fun b hb => by
      obtain ⟨p, hp, _⟩ := (g4 b hb).1
      exact ⟨p, by rw [hst]; exact hp⟩) hrun
    obtain ⟨A', eA, BA, f1, f2, f3, f4, f5⟩ := ih st st' r' hst
      (fun y hy => hN y (List.mem_cons_of_mem _ hy)) e2
    have eM : lazeMergeEnt sofs A2 e = some e := by
      unfold lazeMergeEnt
      rw [ite_eq_left g1]
    refine ⟨e :: A', ?_, BlkE.soft e blk c g1 g2 g3 g4 g5 g6 g7 g8 g9 BA, f1, f2, f3, fun b hb hne => ?_,
      fun y hy => ?_⟩
    · rw [List.mapM_cons, eM, eA]; rfl
    · rcases List.mem_append.1 hb with hb | hb
      · exact absurd (i1 b hb) hne
      · exact f4 b hb hne
    · rcases List.mem_append.1 hy with hy | hy
      · exact ⟨⟨y, List.mem_append_left _ hy, rfl⟩, Or.inr (List.mem_append_left _ hy)⟩
      · obtain ⟨⟨b, hb, eb⟩, hh⟩ := f5 y hy
        exact ⟨⟨b, List.mem_append_right _ hb, eb⟩, hh.imp id (List.mem_append_right _)⟩

/-! ## The `skip` over the entries of the second need -/

/-- **The entries of the second need that are kept**: an entry that is not soft is dropped on both sides (its
block is in the first need exactly where its identifier is in the first `laze`), a block of soft labels is kept
whole, where no soft label of the second need is a label of the first. -/
theorem filter_rel {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} (hmo : Ren1 ρ.mo) {A1 : List (LazeEnt LS)}
    {B1 : List (LazyEnt LS)} (h1 : BlkE sofs sofp ρ A1 B1) {A2 : List (LazeEnt LS)} {B2 : List (LazyEnt LS)}
    (h2 : BlkE sofs sofp ρ A2 B2) :
    (∀ b ∈ B2, HoonMap.get sofp b.o ≠ Option.none → ∀ y ∈ B1, y.o ≠ b.o) →
    BlkE sofs sofp ρ (A2.filter fun e => !((A1.any fun x => x.o == e.o) && !sofsHas sofs e.o))
      (B2.filter fun e => !(seen (S := LS) (fun e : LazyEnt LS => e.o) B1 e.o)) := by
  induction h2 with
  | nil => intro _; exact BlkE.nil
  | one e x g1 g2 g3 g4 g5 g6 _ ih =>
    intro hsoft
    have ihh := ih (fun b hb => hsoft b (List.mem_cons_of_mem _ hb))
    have hiff := has_rel hmo g1 g2 g3 h1
    rw [List.filter_cons, List.filter_cons]
    by_cases hx : ∃ b ∈ B1, b.o = x.o
    · have hc1 : (!((A1.any fun y => y.o == e.o) && !sofsHas sofs e.o)) = false := by
        have : (A1.any fun y => y.o == e.o) = true := by
          obtain ⟨a, ha, hae⟩ := hiff.2 hx
          exact List.any_eq_true.2 ⟨a, ha, beq_iff_eq.2 hae⟩
        rw [this, g1]; rfl
      have hc2 : (!(seen (S := LS) (fun e : LazyEnt LS => e.o) B1 x.o)) = false := by
        rw [seen_eq]
        obtain ⟨b, hb, hbe⟩ := hx
        have : x.o ∈ B1.map (fun e : LazyEnt LS => e.o) := List.mem_map.2 ⟨b, hb, hbe⟩
        simp [this]
      rw [hc1, hc2, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      exact ihh
    · have hc1 : (!((A1.any fun y => y.o == e.o) && !sofsHas sofs e.o)) = true := by
        have : (A1.any fun y => y.o == e.o) = false := by
          rw [List.any_eq_false]
          intro a ha hae
          exact hx (hiff.1 ⟨a, ha, beq_iff_eq.1 hae⟩)
        rw [this]; rfl
      have hc2 : (!(seen (S := LS) (fun e : LazyEnt LS => e.o) B1 x.o)) = true := by
        rw [seen_eq]
        have : ¬ x.o ∈ B1.map (fun e : LazyEnt LS => e.o) := fun hm => by
          obtain ⟨b, hb, hbe⟩ := List.mem_map.1 hm
          exact hx ⟨b, hb, hbe⟩
        simp [this]
      rw [hc1, hc2, ite_eq_left rfl, ite_eq_left rfl]
      exact BlkE.one e x g1 g2 g3 g4 g5 g6 ihh
  | soft e blk c g1 g2 g3 g4 g5 g6 g7 g8 g9 _ ih =>
    intro hsoft
    have ihh := ih (fun b hb => hsoft b (List.mem_append_right _ hb))
    rw [List.filter_cons, List.filter_append]
    have hc1 : (!((A1.any fun y => y.o == e.o) && !sofsHas sofs e.o)) = true := by rw [g1]; simp
    have hblk : blk.filter (fun e => !(seen (S := LS) (fun e : LazyEnt LS => e.o) B1 e.o)) = blk := by
      apply List.filter_eq_self.2
      intro b hb
      rw [seen_eq]
      obtain ⟨p, hp, _⟩ := (g4 b hb).1
      have : ¬ b.o ∈ B1.map (fun e : LazyEnt LS => e.o) := fun hm => by
        obtain ⟨y, hy, hye⟩ := List.mem_map.1 hm
        exact hsoft b (List.mem_append_left _ hb) (by rw [hp]; simp) y hy hye
      simp [this]
    rw [hc1, ite_eq_left rfl, hblk]
    exact BlkE.soft e blk c g1 g2 g3 g4 g5 g6 g7 g8 g9 ihh

/-! ## The step law -/

set_option maxHeartbeats 1600000 in
/-- **The arm `+laze-copy` against `+copy-lazy`: the step law of the relation by blocks.**  Where `+copy-lazy`
answers on two lazy needs related by blocks, in one state, to two `laze`s with normal shapes, `+laze-copy`
answers on the `laze`s, and the results are related by blocks.  The renamings of the blocks and of the forks are
one to one.  Handed back: `sofp.gen`, `soft.gen` and `bo-gen` are as they were; every entry of the result is at
the label of an entry of one of the two needs, and is such an entry or asks for something. -/
theorem copy_rel {sofs : LS} {ρ : Rens} (hmo : Ren1 ρ.mo) (hmf : Ren1 ρ.mf) {o : Nat} {l1 l2 : Laze LS}
    {z1 z2 z : Lazy LS} {st st' : GenSf TM} (h1 : RelB sofs st.sofp ρ l1 z1) (h2 : RelB sofs st.sofp ρ l2 z2)
    (hN1 : NormO l1.sure.ned ∧ ∀ e ∈ l1.ents, NormO e.sure.ned)
    (hN2 : NormO l2.sure.ned ∧ ∀ e ∈ l2.ents, NormO e.sure.ned)
    (hrun : copyLazyLS o z1 z2 st = some (z, st')) :
    ∃ l, lazeCopy sofs l1 l2 = some l ∧ RelB sofs st'.sofp ρ l z ∧ st'.sofp = st.sofp ∧ st'.soft = st.soft ∧
      st'.g.bo = st.g.bo ∧
      ∀ y ∈ z.ents, (∃ b ∈ z1.ents ++ z2.ents, y.o = b.o) ∧
        (sureEmpty y.sure = false ∨ y ∈ z1.ents ++ z2.ents) := by
  unfold copyLazyLS at hrun
  obtain ⟨⟨ned, ops⟩, s1, e1, hrun⟩ := bind_some hrun
  obtain ⟨gC, eC, rfl⟩ := liftS_inv e1
  obtain ⟨u, s2, e2, hrun⟩ := bind_some hrun
  obtain ⟨g2, eA, rfl⟩ := liftS_inv e2
  obtain ⟨eo, ebo⟩ := copyNeed_ord eC (by rw [← h1.ned]; exact hN1.1) (by rw [← h2.ned]; exact hN2.1)
  have ebo2 : g2.bo = gC.bo := addOps_bo eA
  dsimp only at hrun
  have nS : uniOrd l1.sure.ned l2.sure.ned = needToOrd ned := by rw [eo, h1.ned, h2.ned]
  have lS : SetEq (HoonSet.uni l1.sure.lok l2.sure.lok) (HoonSet.uni z1.sure.lok z2.sure.lok) :=
    setEq_uni h1.lok h2.lok
  have em1 := h1.ents.isEmpty
  have em2 := h2.ents.isEmpty
  have hbo : g2.bo = st.g.bo := by rw [ebo2, ebo]
  unfold lazeCopy
  dsimp only
  by_cases c2 : z2.ents.isEmpty = true
  · rw [ite_eq_left c2] at hrun
    have hrun' : some ((⟨⟨ned, HoonSet.uni z1.sure.lok z2.sure.lok⟩, z1.ents⟩ : Lazy LS),
        (⟨g2, st.soft, st.sofp⟩ : GenSf TM)) = some (z, st') := hrun
    cases hrun'
    rw [ite_eq_left (by rw [em2]; exact c2)]
    exact ⟨_, rfl, ⟨nS, lS, h1.ents⟩, rfl, rfl, hbo, fun y hy =>
      ⟨⟨y, List.mem_append_left _ hy, rfl⟩, Or.inr (List.mem_append_left _ hy)⟩⟩
  · rw [ite_eq_right c2] at hrun
    rw [ite_eq_right (by rw [em2]; exact c2)]
    by_cases c1 : z1.ents.isEmpty = true
    · rw [ite_eq_left c1] at hrun
      have hrun' : some ((⟨⟨ned, HoonSet.uni z1.sure.lok z2.sure.lok⟩, z2.ents⟩ : Lazy LS),
          (⟨g2, st.soft, st.sofp⟩ : GenSf TM)) = some (z, st') := hrun
      cases hrun'
      rw [ite_eq_left (by rw [em1]; exact c1)]
      exact ⟨_, rfl, ⟨nS, lS, h2.ents⟩, rfl, rfl, hbo, fun y hy =>
        ⟨⟨y, List.mem_append_right _ hy, rfl⟩, Or.inr (List.mem_append_right _ hy)⟩⟩
    · rw [ite_eq_right c1] at hrun
      rw [ite_eq_right (by rw [em1]; exact c1)]
      by_cases ct : (!(tagsOnce (z2.ents.map fun e => e.o))) = true
      · rw [ite_eq_left ct] at hrun
        have hrun' : (Option.none : Option (Lazy LS × GenSf TM)) = some (z, st') := hrun
        cases hrun'
      · rw [ite_eq_right ct] at hrun
        obtain ⟨merged, s3, eM, hrun⟩ := bind_some hrun
        have hrun' : some ((⟨⟨ned, HoonSet.uni z1.sure.lok z2.sure.lok⟩, merged ++ z2.ents.filter fun e =>
            !(seen (S := LS) (fun e : LazyEnt LS => e.o) z1.ents e.o)⟩ : Lazy LS), s3) = some (z, st') := hrun
        cases hrun'
        obtain ⟨A', eA', BA, f1, f2, f3, f4, f5⟩ :=
          merge_rel hmo hmf h2.ents hN2.2 h1.ents (⟨g2, st.soft, st.sofp⟩ : GenSf TM) st' merged rfl hN1.2 eM
        have BF := filter_rel hmo h1.ents h2.ents (fun b hb hne y hy hye => by
          have := f4 y hy (by rw [hye]; exact index_has hb)
          rw [hye] at this
          exact hne this)
        have f3' : st'.g.bo = g2.bo := f3
        rw [eA']
        refine ⟨_, rfl, ?_, f1, f2, by rw [f3']; exact hbo, fun y hy => ?_⟩
        · rw [f1]; exact ⟨nS, lS, BA.append BF⟩
        · rcases List.mem_append.1 hy with hy | hy
          · obtain ⟨⟨b, hb, e⟩, hh⟩ := f5 y hy
            exact ⟨⟨b, List.mem_append_left _ hb, e⟩, hh.imp id (List.mem_append_left _)⟩
          · have hy2 := (List.mem_filter.1 hy).1
            exact ⟨⟨y, List.mem_append_right _ hy2, rfl⟩, Or.inr (List.mem_append_right _ hy2)⟩

end Drv
end Formalization.SkaModel.RunSpec
