import lemmas.Ska.RunTotalLeap

/-!
# The run returns: `%6` under `%next` (phases S and F; track T, README Gaps 34)

The arms the case `%6` under a goal `%next` has and no other case: `+fork` (`+fork-sure`,
`+fork-need`, the loop over forks and bonds with `+copy-tag`, `+proxy`, `+insert-hop`) and `+sect`
with its thread.  Each returns, as a step of `Up`:

* `Up.put`: one block replaced, by one with no parameter that ends in a `%hop` where it was a
  tagged one of that shape, and by one that hops to the same block where it was untagged.
* `oo_ret`, `emir_ret` (a label with no block yet), `copyTag_ret` (two labels with no block yet),
  `insertHop_ret` (a tagged block with no parameter that ends in a `%hop`; the body goes to a
  label with no block yet), `forkNeedGo_ret`, `forkNeed_ret`, `forkSure_ret`.
* `sectStep_ret`, `sectFold_ret`, `jabBlock_ret`, **`sectThread_ret`**: the thread of `+sect`
  returns when the two ends hop to one block, which is there and has no tag.
* **`sect_ret`**: `+sect` returns the fork of the two branches' needs at two new labels.
* **`sixSimpleT`**: phase S (`SixSimpleT`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## One block written -/

theorem nob_get {g : Gen Map} {o : Nat} (h : ¬ HasB g o) : HoonMap.get g.blocks o = Option.none := by
  unfold HasB at h
  cases e : HoonMap.get g.blocks o with
  | none => rfl
  | some b => rw [e] at h; exact absurd rfl h

/-- **One block written**, at a made label: where a tagged block with no parameter that ends in a
`%hop` was, the new one is so; where an untagged block hopped, the new one hops. -/
theorem Up.put {g : Gen Map} {o : Nat} {b' : Blob} (lo : o < g.bo)
    (hh : HasT g o → HopB g o → b'.par = [] ∧ ∃ t, b'.fin = Termin.hop t)
    (hs : ¬ HasT g o → ∀ t, HopTo g o t → ∃ j, b'.fin = Termin.hop j ∧ j.there = t) :
    Up g { g with blocks := HoonMap.put g.blocks o b' } := by
  refine ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun o' h => ?_, fun _ h => h, fun o' h => ?_, fun _ h => Or.inl h,
    fun o' _ ht hb => ?_, fun o' _ ht t hb => ?_⟩
  · unfold HasB at h ⊢
    simp only [HoonMap.get_put]
    split
    · rfl
    · exact h
  · unfold HasB at h ⊢
    simp only [HoonMap.get_put] at h
    split at h
    · rename_i e; exact Or.inr (by rw [e]; exact lo)
    · exact Or.inl h
  · by_cases e : o' = o
    · subst e
      obtain ⟨hp, t, hf⟩ := hh ht hb
      exact ⟨b', by simp only [HoonMap.get_put, if_true], hp, t, hf⟩
    · obtain ⟨b, eb, rest⟩ := hb
      exact ⟨b, by simp only [HoonMap.get_put, if_neg e]; exact eb, rest⟩
  · by_cases e : o' = o
    · subst e
      obtain ⟨j, hf, hj⟩ := hs ht t hb
      exact ⟨b', by simp only [HoonMap.get_put, if_true], j, hf, hj⟩
    · obtain ⟨b, eb, rest⟩ := hb
      exact ⟨b, by simp only [HoonMap.get_put, if_neg e]; exact eb, rest⟩

theorem OnlyRe.same {g g' : Gen Map} (h : OnlyRe g g') :
    g'.bo = g.bo ∧ g'.blocks = g.blocks ∧ g'.tags = g.tags ∧ g'.drop = g.drop := by
  obtain ⟨k, rfl, -⟩ := h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## The primitives of `+fork` -/

theorem oo_ret (g : Gen Map) : Ret (oo : CM Map Nat) g fun o g' =>
    o = g.bo ∧ Up g g' ∧ g'.bo = g.bo + 1 ∧ g'.re = g.re ∧ g'.blocks = g.blocks ∧ g'.tags = g.tags :=
  ⟨_, _, rfl, rfl, Up.of_eq rfl (Nat.le_refl _) (Nat.le_succ _) rfl rfl, rfl, rfl, rfl, rfl⟩

theorem idM_ret (g : Gen Map) : Ret (idM : CM Map Nat) g fun _ g' =>
    Up g g' ∧ g'.bo = g.bo ∧ g'.re = g.re ∧ g'.blocks = g.blocks ∧ g'.tags = g.tags :=
  ⟨_, _, rfl, Up.of_eq rfl (Nat.le_refl _) (Nat.le_refl _) rfl rfl, rfl, rfl, rfl, rfl⟩

theorem getCond_ret (g : Gen Map) : Ret (getCond : CM Map (Map (Nat × List Nat))) g fun _ g' => g' = g :=
  ⟨_, _, rfl, rfl⟩

/-- **`+emir` at a made label with no block yet.** -/
theorem emir_ret (o : Nat) (b : Blob) {g : Gen Map} (hd : g.drop = false) (hn : ¬ HasB g o) (lo : o < g.bo) :
    Ret (emir o b : CM Map Unit) g fun _ g' =>
      Up g g' ∧ g'.bo = g.bo ∧ g'.re = g.re ∧ g'.tags = g.tags ∧ HoonMap.get g'.blocks o = some b ∧
        ∀ o', o' ≠ o → HoonMap.get g'.blocks o' = HoonMap.get g.blocks o' := by
  refine ⟨(), { g with blocks := HoonMap.put g.blocks o b }, by simp [emir, hd],
    Up.put lo (fun _ h => absurd h.hasB hn) (fun _ t h => absurd h.hasB hn), rfl, rfl, rfl,
    by simp only [HoonMap.get_put, if_true], fun o' h => by simp only [HoonMap.get_put, if_neg h]⟩

/-- **`+copy-tag` to two made labels with no block yet.** -/
theorem copyTag_ret {g : Gen Map} (hd : g.drop = false) {frm a b : Nat} (hf : HasT g frm) (ha : ¬ HasB g a)
    (la : a < g.bo) (hb : ¬ HasB g b) (lb : b < g.bo) :
    Ret (copyTag frm [a, b] : CM Map Unit) g fun _ g' =>
      Up g g' ∧ g'.bo = g.bo ∧ g'.re = g.re ∧ g'.blocks = g.blocks ∧ HasT g' a ∧ HasT g' b ∧
        ∀ o, HasT g' o → HasT g o ∨ o = a ∨ o = b := by
  obtain ⟨region, er⟩ := Option.isSome_iff_exists.mp hf
  refine ⟨(), { g with tags := HoonMap.put (HoonMap.put g.tags a region) b region },
    by simp [copyTag, hd, er], ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · refine ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ h => h, fun o h => ?_, fun _ h => Or.inl h, fun o h => ?_,
      fun _ _ _ h => h, fun _ _ _ _ h => h⟩
    · unfold HasT at h ⊢
      simp only [HoonMap.get_put]
      split
      · rfl
      · split
        · rfl
        · exact h
    · unfold HasT at h ⊢
      simp only [HoonMap.get_put] at h
      split at h
      · rename_i e; exact Or.inr ⟨by rw [e]; exact lb, Or.inr (by rw [e]; exact hb)⟩
      · split at h
        · rename_i e; exact Or.inr ⟨by rw [e]; exact la, Or.inr (by rw [e]; exact ha)⟩
        · exact Or.inl h
  · unfold HasT
    simp only [HoonMap.get_put]
    split <;> simp
  · unfold HasT
    simp only [HoonMap.get_put, if_true, Option.isSome_some]
  · intro o h
    unfold HasT at h ⊢
    simp only [HoonMap.get_put] at h
    split at h
    · rename_i e; exact Or.inr (Or.inr e)
    · split at h
      · rename_i e; exact Or.inr (Or.inl e)
      · exact Or.inl h

/-- **`+insert-hop` at a tagged block with no parameter that ends in a `%hop`**, its body moved
to a made label with no block yet. -/
theorem insertHop_ret {g : Gen Map} (hd : g.drop = false) {a o1 o2 : Nat} (ha : HopB g a) (hta : HasT g a)
    (la : a < g.bo) (hn : ¬ HasB g o2) (l2 : o2 < g.bo) :
    Ret (insertHop a o1 o2 : CM Map Unit) g fun _ g' =>
      Up g g' ∧ g'.bo = g.bo ∧ g'.re = g.re ∧ g'.tags = g.tags ∧
        ∀ o', o' ≠ a → o' ≠ o2 → HoonMap.get g'.blocks o' = HoonMap.get g.blocks o' := by
  obtain ⟨b, e, hp, t, hfin⟩ := ha
  have u1 : Up g { g with blocks := HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩ } :=
    Up.put l2 (fun _ h => absurd h.hasB hn) (fun _ t h => absurd h.hasB hn)
  have u2 : Up { g with blocks := HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩ }
      { g with blocks := HoonMap.put (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) a ⟨b.par, [], Termin.hop ⟨[], o1⟩⟩ } :=
    Up.put (g := { g with blocks := HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩ }) la
      (fun _ _ => ⟨hp, _, rfl⟩) (fun h => absurd hta h)
  refine ⟨(), _, ?_, u1.trans u2, rfl, rfl, rfl, fun o' h1 h2 => by simp only [HoonMap.get_put, if_neg h1, if_neg h2]⟩
  simp [insertHop, hd, e, hfin, hp]

/-- The loop of `+fork-need` returns two needs with registers below the new counter. -/
theorem forkNeedGo_ret : ∀ (ned : Need) (g : Gen Map), Ret (forkNeedGo ned : CM Map (Need × Need)) g fun p g' =>
    OnlyRe g g' ∧ NB g'.re p.1 ∧ NB g'.re p.2 := by
  intro ned
  induction ned with
  | none => intro g; unfold forkNeedGo; exact Ret.pure ⟨OnlyRe.refl g, nb_none _, nb_none _⟩
  | this r =>
    intro g
    unfold forkNeedGo
    refine Ret.bind (ret_re g) fun r0 g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (ret_re _) fun r1 g2 h2 => ?_
    obtain ⟨rfl, rfl⟩ := h2
    exact Ret.pure ⟨(OnlyRe.succ g).trans (OnlyRe.succ _), nb_this (show g.re < g.re + 1 + 1 by omega),
      nb_this (show g.re + 1 < g.re + 1 + 1 by omega)⟩
  | pair p q ihp ihq =>
    intro g
    unfold forkNeedGo
    refine Ret.bind (ihp g) fun x g1 h1 => ?_
    obtain ⟨a0, a1⟩ := x
    refine Ret.bind (ihq g1) fun y g2 h2 => ?_
    obtain ⟨c0, c1⟩ := y
    refine Ret.pure ⟨h1.1.trans h2.1, fun r hr => ?_, fun r hr => ?_⟩
    · rcases hr with hr | hr
      · exact Nat.lt_of_lt_of_le (h1.2.1 r hr) h2.1.le
      · exact h2.2.1 r hr
    · rcases hr with hr | hr
      · exact Nat.lt_of_lt_of_le (h1.2.2 r hr) h2.1.le
      · exact h2.2.2 r hr
  | both d h t ihh iht =>
    intro g
    unfold forkNeedGo
    refine Ret.bind (ret_re g) fun r0 g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (ret_re _) fun r1 g2 h2 => ?_
    obtain ⟨rfl, rfl⟩ := h2
    refine Ret.bind (ihh _) fun x g3 h3 => ?_
    obtain ⟨a0, a1⟩ := x
    refine Ret.bind (iht g3) fun y g4 h4 => ?_
    obtain ⟨c0, c1⟩ := y
    have l3 : g.re + 1 + 1 ≤ g3.re := h3.1.le
    have l4 := h4.1.le
    refine Ret.pure ⟨((OnlyRe.succ g).trans (OnlyRe.succ _)).trans (h3.1.trans h4.1), fun r hr => ?_, fun r hr => ?_⟩
    · rcases hr with hr | hr | hr
      · have : r = g.re := hr
        show r < g4.re; omega
      · exact Nat.lt_of_lt_of_le (h3.2.1 r hr) l4
      · exact h4.2.1 r hr
    · rcases hr with hr | hr | hr
      · have : r = g.re + 1 := hr
        show r < g4.re; omega
      · exact Nat.lt_of_lt_of_le (h3.2.2 r hr) l4
      · exact h4.2.2 r hr

/-- **`+fork-need` returns**: two needs with registers below the counter, two blocks with no
parameter at `o0` and `o1` that hop to one new block (the join). -/
theorem forkNeed_ret {g : Gen Map} (hd : g.drop = false) (ned : Need) (o : Nat) {o0 o1 : Nat} (n0 : ¬ HasB g o0)
    (l0 : o0 < g.bo) (n1 : ¬ HasB g o1) (l1 : o1 < g.bo) (ne : o0 ≠ o1) :
    Ret (forkNeed ned o o0 o1 : CM Map (Need × Need)) g fun p g' =>
      Up g g' ∧ g'.drop = false ∧ NB g'.re p.1 ∧ NB g'.re p.2 ∧ g'.tags = g.tags ∧ g'.bo = g.bo + 1 ∧
        HopB g' o0 ∧ HopB g' o1 ∧ HopTo g' o0 g.bo ∧ HopTo g' o1 g.bo ∧ HasB g' g.bo ∧
        ∀ o', o' ≠ o0 → o' ≠ o1 → o' ≠ g.bo → HoonMap.get g'.blocks o' = HoonMap.get g.blocks o' := by
  unfold forkNeed
  refine Ret.bind (forkNeedGo_ret ned g) fun x g1 h1 => ?_
  obtain ⟨m0, m1⟩ := x
  obtain ⟨r1, nb0, nb1⟩ := h1
  obtain ⟨bo1, bl1, t1, dr1⟩ := r1.same
  have d1 : g1.drop = false := dr1.trans hd
  refine Ret.bind (emit_ret _ d1) fun barg g2 h2 => ?_
  obtain ⟨rfl, u2, b2, r2, bo2, t2, e2, ne2⟩ := h2
  have d2 : g2.drop = false := u2.drop.trans d1
  have n02 : ¬ HasB g2 o0 := by unfold HasB at n0 ⊢; rw [ne2 o0 (by omega), bl1]; exact n0
  refine Ret.bind (emir_ret o0 _ d2 n02 (by omega)) fun _ g3 h3 => ?_
  obtain ⟨u3, bo3, r3, t3, e3, ne3⟩ := h3
  have n13 : ¬ HasB g3 o1 := by unfold HasB at n1 ⊢; rw [ne3 o1 ne.symm, ne2 o1 (by omega), bl1]; exact n1
  refine Ret.bind (emir_ret o1 _ (u3.drop.trans d2) n13 (by omega)) fun _ g4 h4 => ?_
  obtain ⟨u4, bo4, r4, t4, e4, ne4⟩ := h4
  refine Ret.pure ⟨r1.up.trans ((u2.trans u3).trans u4), u4.drop.trans (u3.drop.trans d2), nb0.mono (by omega),
    nb1.mono (by omega), by rw [t4, t3, t2, t1], by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨_, by rw [ne4 o0 ne]; exact e3, rfl, _, rfl⟩
  · exact ⟨_, e4, rfl, _, rfl⟩
  · exact ⟨_, by rw [ne4 o0 ne]; exact e3, _, rfl, bo1⟩
  · exact ⟨_, e4, _, rfl, bo1⟩
  · unfold HasB; rw [← bo1, ne4 _ (by omega), ne3 _ (by omega), e2]; rfl
  · intro o' h0 h1 hb
    rw [ne4 o' h1, ne3 o' h0, ne2 o' (by omega), bl1]

/-- **`+fork-sure` returns** (`forkNeed_ret` with the looks of the sure need). -/
theorem forkSure_ret {g : Gen Map} (hd : g.drop = false) {sur : Sure S} (hl : LokOK sur) (o : Nat) {o0 o1 : Nat}
    (n0 : ¬ HasB g o0) (l0 : o0 < g.bo) (n1 : ¬ HasB g o1) (l1 : o1 < g.bo) (ne : o0 ≠ o1) :
    Ret (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) g fun p g' =>
      Up g g' ∧ g'.drop = false ∧ SOK g'.re p.1 ∧ SOK g'.re p.2 ∧ g'.tags = g.tags ∧ g'.bo = g.bo + 1 ∧
        HopB g' o0 ∧ HopB g' o1 ∧ HopTo g' o0 g.bo ∧ HopTo g' o1 g.bo ∧ HasB g' g.bo ∧
        ∀ o', o' ≠ o0 → o' ≠ o1 → o' ≠ g.bo → HoonMap.get g'.blocks o' = HoonMap.get g.blocks o' := by
  unfold forkSure
  refine Ret.bind (forkNeed_ret hd sur.ned o n0 l0 n1 l1 ne) fun x g' h => ?_
  obtain ⟨m0, m1⟩ := x
  obtain ⟨u, d, nb0, nb1, rest⟩ := h
  exact Ret.pure ⟨u, d, ⟨hl, nb0⟩, ⟨hl, nb1⟩, rest⟩

/-! ## `+sect` -/

/-- Only the register counter and `cond` changed. -/
def OnlyRC (g g' : Gen Map) : Prop :=
  g'.blocks = g.blocks ∧ g'.tags = g.tags ∧ g'.bo = g.bo ∧ g'.drop = g.drop ∧ g.re ≤ g'.re

theorem OnlyRC.refl (g : Gen Map) : OnlyRC g g := ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem OnlyRC.trans {a b c : Gen Map} (h1 : OnlyRC a b) (h2 : OnlyRC b c) : OnlyRC a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    Nat.le_trans h1.2.2.2.2 h2.2.2.2.2⟩

theorem OnlyRC.up {g g' : Gen Map} (h : OnlyRC g g') : Up g g' :=
  Up.of_eq h.2.2.2.1 h.2.2.2.2 (Nat.le_of_eq h.2.2.1.symm) h.1 h.2.1

/-- One step of a `rep` of `+sect` returns. -/
theorem sectStep_ret (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) (acc : SectAcc Map) (k : Nat)
    (g : Gen Map) : Ret (sectStep rid yes made acc k : CM Map (SectAcc Map)) g fun _ g' => OnlyRC g g' := by
  unfold Ret sectStep
  dsimp only
  split
  · exact ⟨_, _, rfl, OnlyRC.refl g⟩
  · split
    · exact ⟨_, _, rfl, OnlyRC.refl g⟩
    · split
      · exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
      · exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, Nat.le_succ _⟩

/-- A `rep` of `+sect` returns. -/
theorem sectFold_ret (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) : ∀ (ks : List Nat) (acc : SectAcc Map)
    (g : Gen Map), Ret (ks.foldlM (sectStep rid yes made) acc : CM Map (SectAcc Map)) g fun _ g' => OnlyRC g g'
  | [], acc, g => by rw [List.foldlM_nil]; exact Ret.pure (OnlyRC.refl g)
  | k :: ks, acc, g => by
    rw [List.foldlM_cons]
    exact Ret.bind (sectStep_ret rid yes made acc k g) fun acc' g1 h1 =>
      (sectFold_ret rid yes made ks acc' g1).mono fun _ _ h => h1.trans h

theorem jabBlock_ret {g : Gen Map} {o : Nat} {b b' : Blob} {f : Blob → Option Blob}
    (e : HoonMap.get g.blocks o = some b) (ef : f b = some b') :
    Ret (jabBlock o f : CM Map Unit) g fun _ g' => g' = { g with blocks := HoonMap.put g.blocks o b' } :=
  ⟨(), _, by simp [jabBlock, e, ef], rfl⟩

/-- **The thread of `+sect` returns** when the two ends hop to one block, which is there and has
no tag: only those three blocks change, each keeping where it hops. -/
theorem sectThread_ret {g : Gen Map} {rid o0 o1 tgt : Nat} {cB cW : Map (Nat × List Nat)} {b0 b1 : Blob}
    {t0 t1 : Jmp} (e0 : HoonMap.get g.blocks o0 = some b0) (f0 : b0.fin = Termin.hop t0)
    (e1 : HoonMap.get g.blocks o1 = some b1) (f1 : b1.fin = Termin.hop t1) (h0 : t0.there = tgt)
    (h1 : t1.there = tgt) (ht : HasB g tgt) (nt : ¬ HasT g tgt) (l0 : o0 < g.bo) (l1 : o1 < g.bo) (lt : tgt < g.bo)
    (n01 : o0 ≠ o1) (n0t : o0 ≠ tgt) (n1t : o1 ≠ tgt) :
    Ret (sectThread rid o0 o1 cB cW : CM Map Unit) g fun _ g' =>
      Up g g' ∧ g'.bo = g.bo ∧
        ∀ o, o ≠ o0 → o ≠ o1 → o ≠ tgt → HoonMap.get g'.blocks o = HoonMap.get g.blocks o := by
  obtain ⟨bt, et⟩ := Option.isSome_iff_exists.mp ht
  have key : ∀ (m0 m1 : Map (Nat × List Nat)), Ret (do
      let acc ← (HoonMapKeys.keys m0).foldlM (sectStep rid true m0)
        ((HoonMap.empty, t0.args, t1.args, bt.par) : SectAcc Map)
      let acc ← (HoonMapKeys.keys m1).foldlM (sectStep rid false m1) acc
      jabBlock tgt (fun b => some { b with par := acc.2.2.2 })
      jabBlock o0 (lensHop acc.2.1)
      jabBlock o1 (lensHop acc.2.2.1) : CM Map Unit) g fun _ g' =>
        Up g g' ∧ g'.bo = g.bo ∧
          ∀ o, o ≠ o0 → o ≠ o1 → o ≠ tgt → HoonMap.get g'.blocks o = HoonMap.get g.blocks o := by
    intro m0 m1
    refine Ret.bind (sectFold_ret rid true m0 _ _ g) fun acc1 g1 r1 => ?_
    refine Ret.bind (sectFold_ret rid false m1 _ acc1 g1) fun acc2 g2 r2 => ?_
    have r := r1.trans r2
    have et2 : HoonMap.get g2.blocks tgt = some bt := by rw [r.1]; exact et
    have nt2 : ¬ HasT g2 tgt := by unfold HasT at nt ⊢; rw [r.2.1]; exact nt
    refine Ret.bind (jabBlock_ret et2 rfl) fun _ g3 e3 => ?_
    have u3 : Up g2 g3 := by
      rw [e3]
      exact Up.put (by rw [r.2.2.1]; exact lt) (fun h _ => absurd h nt2)
        (fun _ t ⟨b, eb, j, fj, hj⟩ => ⟨j, by rw [et2] at eb; cases eb; exact fj, hj⟩)
    have e03 : HoonMap.get g3.blocks o0 = some b0 := by
      rw [e3]; simp only [HoonMap.get_put, if_neg n0t]; rw [r.1]; exact e0
    have e13 : HoonMap.get g3.blocks o1 = some b1 := by
      rw [e3]; simp only [HoonMap.get_put, if_neg n1t]; rw [r.1]; exact e1
    have bo3 : g3.bo = g.bo := by rw [e3]; exact r.2.2.1
    refine Ret.bind (jabBlock_ret (b' := { b0 with fin := Termin.hop { t0 with args := acc2.2.1 } }) e03
      (by unfold lensHop; rw [f0])) fun _ g4 e4 => ?_
    have u4 : Up g3 g4 := by
      rw [e4]
      exact Up.put (by rw [bo3]; exact l0)
        (fun _ ⟨b, eb, hp, _⟩ => ⟨by rw [e03] at eb; cases eb; exact hp, _, rfl⟩)
        (fun _ t ⟨b, eb, j, fj, hj⟩ => ⟨_, rfl, by
          rw [e03] at eb; cases eb; rw [f0] at fj; cases fj; exact hj⟩)
    have e14 : HoonMap.get g4.blocks o1 = some b1 := by
      rw [e4]; simp only [HoonMap.get_put, if_neg n01.symm]; exact e13
    have bo4 : g4.bo = g.bo := by rw [e4]; exact bo3
    refine (jabBlock_ret (b' := { b1 with fin := Termin.hop { t1 with args := acc2.2.2.1 } }) e14
      (by unfold lensHop; rw [f1])).mono fun _ g5 e5 => ?_
    have u5 : Up g4 g5 := by
      rw [e5]
      exact Up.put (by rw [bo4]; exact l1)
        (fun _ ⟨b, eb, hp, _⟩ => ⟨by rw [e14] at eb; cases eb; exact hp, _, rfl⟩)
        (fun _ t ⟨b, eb, j, fj, hj⟩ => ⟨_, rfl, by
          rw [e14] at eb; cases eb; rw [f1] at fj; cases fj; exact hj⟩)
    refine ⟨((r.up.trans u3).trans u4).trans u5, by rw [e5]; exact bo4, fun o k0 k1 kt => ?_⟩
    rw [e5]; simp only [HoonMap.get_put, if_neg k1]
    rw [e4]; simp only [HoonMap.get_put, if_neg k0]
    rw [e3]; simp only [HoonMap.get_put, if_neg kt]
    rw [r.1]
  obtain ⟨x, g', ek, hk⟩ := key (difM g.cond cW) (difM cW cB)
  refine ⟨x, g', ?_, hk⟩
  unfold sectThread
  simp only [e0, e1, Option.bind_some, f0, f1, h0, h1, ne_eq, not_true_eq_false, if_false, et]
  exact ek

/-- **`+sect` returns** the fork of the two branches' needs at two new labels, when the two ends
are untagged blocks that hop to one untagged block. -/
theorem sect_ret {π : Nat → Nat} {g : Gen Map} (hd : g.drop = false) {nex0 nex1 : NextL S} (N0 : NOK π g nex0)
    (N1 : NOK π g nex1) {o0 o1 tgt : Nat} (h0 : HopTo g o0 tgt) (h1 : HopTo g o1 tgt) (ht : HasB g tgt)
    (nt : ¬ HasT g tgt) (nu0 : ¬ HasT g o0) (nu1 : ¬ HasT g o1) (l0 : o0 < g.bo) (l1 : o1 < g.bo) (lt : tgt < g.bo)
    (n01 : o0 ≠ o1) (n0t : o0 ≠ tgt) (n1t : o1 ≠ tgt) (rid : Nat) (region : List Nat)
    (cB cW : Map (Nat × List Nat)) :
    Ret (sect nex0 nex1 o0 o1 (rid :: region) cB cW : CM Map (Lazy S × Nat × Nat)) g fun x g' =>
      ∃ π', UpW g π g' π' ∧ g'.drop = false ∧ Lab g' x.2.1 ∧ Lab g' x.2.2 ∧ x.2.2 = π' x.2.1 ∧
        x.1 = mk Sure.bunt [((x.2.1, nex0.laz), (x.2.2, nex1.laz))] [] ∧ LOK π' g' nex0.laz ∧ LOK π' g' nex1.laz := by
  unfold sect
  refine Ret.bind (emit_ret _ hd) fun o0b g1 e1 => ?_
  obtain ⟨rfl, u1, b1, r1, bo1, t1, e1, ne1⟩ := e1
  have d1 := u1.drop.trans hd
  refine Ret.bind (emit_ret _ d1) fun o1b g2 e2 => ?_
  obtain ⟨rfl, u2, b2, r2, bo2, t2, e2, ne2⟩ := e2
  have d2 := u2.drop.trans d1
  refine Ret.bind (setTag_ret g.bo _ g2) fun _ g3 h3 => ?_
  obtain ⟨u3', r3, bo3, t3, e3, m3⟩ := h3
  have u03 : Up g g3 := u3' g (u1.trans u2) (Nat.le_refl _) (by omega)
  have d3 := u03.drop.trans hd
  refine Ret.bind (setTag_ret g1.bo _ g3) fun _ g4 h4 => ?_
  obtain ⟨u4', r4, bo4, t4, e4, m4⟩ := h4
  have u04 : Up g g4 := u4' g u03 (by omega) (by omega)
  have d4 : g4.drop = false := u04.drop.trans hd
  refine Ret.bind (ret_get g4) fun x g4' e => ?_
  rw [e.1, e.2]
  simp only [d4, Bool.false_eq_true, if_false]
  obtain ⟨B0, E0, j0, F0, J0⟩ := u04.same o0 l0 nu0 tgt h0
  obtain ⟨B1, E1, j1, F1, J1⟩ := u04.same o1 l1 nu1 tgt h1
  refine Ret.bind (sectThread_ret (rid := rid) (cB := cB) (cW := cW) E0 F0 E1 F1 J0 J1 (u04.blocks _ ht)
    (u04.untag lt ht nt) (by omega) (by omega) (by omega) n01 n0t n1t) fun _ g5 h5 => ?_
  obtain ⟨u5, bo5, fr5⟩ := h5
  rw [if_neg (not_not_intro N0.args), if_neg (not_not_intro N1.args)]
  have u05 := u04.trans u5
  obtain ⟨π', hy, hlt⟩ : ∃ π' : Nat → Nat, π' g.bo = g1.bo ∧ ∀ o, o < g.bo → π' o = π o :=
    ⟨fun k => if k = g.bo then g1.bo else π k, by simp, fun o ho => by simp [Nat.ne_of_lt ho]⟩
  have w : UpW g π g5 π' := ⟨u05, hlt⟩
  have eY : HoonMap.get g5.blocks g.bo = some ⟨[], [], Termin.hop nex0.th⟩ := by
    rw [fr5 _ (by omega) (by omega) (by omega), e4, e3, ne2 _ (by omega)]; exact e1
  have eN : HoonMap.get g5.blocks g1.bo = some ⟨[], [], Termin.hop nex1.th⟩ := by
    rw [fr5 _ (by omega) (by omega) (by omega), e4, e3]; exact e2
  have labY : Lab g5 g.bo :=
    ⟨by unfold HasB; rw [eY]; rfl, u5.tags _ (m4 _ (t3 d2)), by omega, ⟨_, eY, rfl, _, rfl⟩⟩
  have labN : Lab g5 g1.bo := ⟨by unfold HasB; rw [eN]; rfl, u5.tags _ (t4 d3), by omega, ⟨_, eN, rfl, _, rfl⟩⟩
  exact Ret.pure ⟨π', w, u05.drop.trans hd, labY, labN, hy.symm, rfl, N0.laz.upw w, N1.laz.upw w⟩

/-! ## Phase S -/

/-- No block and no tag at a label not made yet, in a state that differs from a `Below` one by its
label counter. -/
theorem below_fresh {g g' : Gen Map} (hf : Below g) (hb : g'.blocks = g.blocks) (ht : g'.tags = g.tags) {o : Nat}
    (ho : g.bo ≤ o) : ¬ HasB g' o ∧ ¬ HasT g' o :=
  ⟨fun h => by unfold HasB at h; rw [hb] at h; have := hf o (Or.inl h); omega,
    fun h => by unfold HasT at h; rw [ht] at h; have := hf o (Or.inr h); omega⟩

/-- **The branches and `+sect`** (what phases S and F share after the fork): the run of the no
branch into `o1`, of the yes branch into `o0`, `+sect`; `o0` and `o1` are untagged blocks that
hop to the untagged block `tgt`. -/
theorem branchesT {rq rr : CGoalL S → List Nat → CM Map (NextL S)} (hq : RunT rq) (hr : RunT rr) {π : Nat → Nat}
    {g : Gen Map} (hd : g.drop = false) (hf : Below g) {l0 l1 : Lazy S} {o0 o1 tgt : Nat} (L0 : LOK π g l0)
    (L1 : LOK π g l1) (h0 : HopTo g o0 tgt) (h1 : HopTo g o1 tgt) (ht : HasB g tgt) (nt : ¬ HasT g tgt)
    (nu0 : ¬ HasT g o0) (nu1 : ¬ HasT g o1) (k0 : o0 < g.bo) (k1 : o1 < g.bo) (kt : tgt < g.bo) (n01 : o0 ≠ o1)
    (n0t : o0 ≠ tgt) (n1t : o1 ≠ tgt) (rid : Nat) (region : List Nat) {β : Type}
    {K : Lazy S × Nat × Nat → CM Map β} {Q : β → Gen Map → Prop}
    (hK : ∀ (yes nuh : Nat) (m0 m1 : Lazy S) (π' : Nat → Nat) (g' : Gen Map), UpW g π g' π' → g'.drop = false →
      Lab g' yes → Lab g' nuh → nuh = π' yes → LOK π' g' m0 → LOK π' g' m1 →
      Ret (K (mk Sure.bunt [((yes, m0), (nuh, m1))] [], yes, nuh)) g' Q) :
    Ret (do
      let condBefore ← getCond
      let nex1 ← rr (CGoalL.next l1 (jmp0 o1)) (rid :: region)
      let condBetween ← getCond
      let nex0 ← rq (CGoalL.next l0 (jmp0 o0)) (rid :: region)
      let x ← sect nex0 nex1 o0 o1 (rid :: region) condBefore condBetween
      K x : CM Map β) g Q := by
  refine Ret.bind (getCond_ret g) fun cB g' e => ?_
  rw [e]
  refine Ret.bind (hr π (CGoalL.next l1 (jmp0 o1)) (rid :: region) g hd hf
    (show NOK π g ⟨_, _⟩ from ⟨rfl, h1.hasB, L1⟩)) fun nex1 g1 p1 => ?_
  obtain ⟨π1, w1, d1, n1⟩ := p1
  refine Ret.bind (getCond_ret g1) fun cW g' e => ?_
  rw [e]
  refine Ret.bind (hq π1 (CGoalL.next l0 (jmp0 o0)) (rid :: region) g1 d1 (w1.1.below hf)
    (show NOK π1 g1 ⟨_, _⟩ from ⟨rfl, w1.1.blocks _ h0.hasB, L0.upw w1⟩)) fun nex0 g2 p2 => ?_
  obtain ⟨π2, w2, d2, n0⟩ := p2
  have u := w1.1.trans w2.1
  refine Ret.bind (sect_ret d2 n0 (n1.upw w2) (u.same o0 k0 nu0 tgt h0) (u.same o1 k1 nu1 tgt h1) (u.blocks _ ht)
    (u.untag kt ht nt) (u.untag k0 h0.hasB nu0) (u.untag k1 h1.hasB nu1) (Nat.lt_of_lt_of_le k0 u.bo)
    (Nat.lt_of_lt_of_le k1 u.bo) (Nat.lt_of_lt_of_le kt u.bo) n01 n0t n1t rid region cB cW) fun x g3 h3 => ?_
  obtain ⟨lazy, yes, nuh⟩ := x
  obtain ⟨π3, w3, d3, labY, labN, hπ, ex, M0, M1⟩ := h3
  simp only at ex labY labN hπ
  subst ex
  exact hK yes nuh _ _ π3 g3 ((w1.trans w2).trans w3) d3 labY labN hπ M0 M1

/-- **Phase S of `%6` under `%next`** (`SixSimpleT`): `+fork-sure`, the branches, `+sect`, the test
under `%pick`. -/
theorem sixSimpleT (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool) : SixSimpleT S Map env snd mono := by
  intro sup p q r hpre hp hq hr π laz th region g hd hf hn hne
  rw [RunPre] at hpre
  have hhp := hinted_some p sup hpre.1
  unfold sixNextSimpleC
  refine Ret.bind (oo_ret g) fun o0 g1 h1 => ?_
  obtain ⟨rfl, u1, bo1, r1, bl1, t1⟩ := h1
  refine Ret.bind (oo_ret g1) fun o1 g2 h2 => ?_
  obtain ⟨rfl, u2, bo2, r2, bl2, t2⟩ := h2
  have u02 := u1.trans u2
  have d2 : g2.drop = false := u02.drop.trans hd
  have nb : ∀ o, g.bo ≤ o → ¬ HasB g2 o ∧ ¬ HasT g2 o := fun o ho =>
    below_fresh hf (bl2.trans bl1) (t2.trans t1) ho
  have hl := (lwf_iff _).mp hn.laz
  refine Ret.bind (forkSure_ret d2 hl.1.1 th.there (nb g.bo (Nat.le_refl _)).1 (by omega) (nb g1.bo (by omega)).1
    (by omega) (by omega)) fun x g3 h3 => ?_
  obtain ⟨s0, s1⟩ := x
  obtain ⟨u3, d3, k0, k1, t3, bo3, hb0, hb1, ht0, ht1, hbt, fr3⟩ := h3
  refine Ret.bind (idM_ret g3) fun rid g4 h4 => ?_
  obtain ⟨u4, bo4, r4, bl4, t4⟩ := h4
  have u04 := (u02.trans u3).trans u4
  have nt4 : ∀ o, g.bo ≤ o → ¬ HasT g4 o := fun o ho h => by
    unfold HasT at h; rw [t4, t3] at h; exact (nb o ho).2 h
  have hop4 : ∀ {o t}, HopTo g3 o t → HopTo g4 o t := fun ⟨b, e, r⟩ => ⟨b, by rw [bl4]; exact e, r⟩
  refine branchesT (π := π) hq hr (u4.drop.trans d3) (u04.below hf) (lok_ofSure (k0.mono (by omega)))
    (lok_ofSure (k1.mono (by omega))) (hop4 ht0) (hop4 ht1) (u4.blocks _ hbt) (nt4 _ (by omega))
    (nt4 _ (Nat.le_refl _)) (nt4 _ (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rid region (fun yes nuh m0 m1 π5 g5 w5 d5 labY labN hπ M0 M1 => ?_)
  have W : UpW g π g5 π5 := (UpW.of_up u04 π).trans w5
  exact (sixTailT hp hhp d5 (W.1.below hf) labY labN hπ M0 M1).mono fun nex g' h => Post.trans W h

end Comp
end SkaModel
end Formalization
