import proofs.Total.RetSplit
import proofs.Total.RetKerf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+spread` at mono `|` returns and keeps the clauses

`+spread` is `+kerf` at the shape `~`, and at a pair `+split`, `+spread` of the tail and `+spread` of the head toward
the block that the tail handed back.  `spreadS_keeps`: from a state with `Fresh`, at a need with `GoalOK` and a jump with
(TH), it returns with `ret.size` registers and a new block with (TH), and only the labels of the entries of the need
stop naming a part.  By induction on the shape: the head half waits while the tail is spread (`GoalOK.across`), since
`+split` gives the two halves no soft label in common (`SoftApart`).

`lest_ret`: the head of a list of `ret.size` registers is there, because a shape has at least one leaf.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Lazy

/-- `+kerf` with (TH) of the block it hands back (`kerfS_keeps` has the block alone). -/
theorem kerfS_keepsT {nex : NextL LS} {s : GenSf TM} (hf : Fresh s) (hg : GoalOK s nex.laz)
    (hth : ThOK s nex.th) :
    Ret (kerfS nex : CMS TM (Nat × Nat)) s (fun x s' => KeepsM s s' ∧
      (∀ l, (∀ e ∈ nex.laz.ents, e.o ≠ l) → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
      s.g.bo ≤ x.1 ∧ ThOK s' (jmp0 x.1)) := by
  unfold kerfS
  refine Ret.bind (emitS_ret _ s hth.hop) fun o s1 h => ?_
  obtain ⟨rfl, k1, hb1, hre1, hbo1⟩ := h
  have hn1 : HoonMap.get s1.sofp s.g.bo = none := by rw [k1.sofp]; exact (hf _ (Nat.le_refl _)).1
  refine Ret.bind (kernS_keeps (hg.keepL k1) hb1 hn1) fun r s2 h2 => ?_
  have hb := h2.1.g.keep.bo
  exact Ret.pure ⟨k1.keepsM.trans h2.1, fun l hl => (by rw [h2.2 l hl, k1.sofp]), Nat.le_refl _,
    rfl, hb1.keep h2.1.g.keep, h2.1.none hn1, by show s.g.bo < s2.g.bo; omega⟩

/-- **`+spread` keeps the clauses** (mono `|`), at every shape. -/
theorem spreadS_keeps : ∀ (ret : Rets) {nex : NextL LS} {s : GenSf TM}, Fresh s → GoalOK s nex.laz →
    ThOK s nex.th →
    Ret (spreadS nex ret : CMS TM (List Nat × Nat)) s (fun x s' => KeepsF s s' ∧ Fresh s' ∧
      Retire s s' nex.laz.ents ∧ x.1.length = ret.size ∧ s.g.bo ≤ x.2 ∧ ThOK s' (jmp0 x.2))
  | Rets.one, nex, s, hf, hg, hth => by
    unfold spreadS
    refine Ret.bind (kerfS_keepsT hf hg hth) fun x s1 h => ?_
    obtain ⟨km, hsame, hge, ht⟩ := h
    exact Ret.pure ⟨km.keepsF, hf.keepM km, Retire.of_same hsame, rfl, hge, ht⟩
  | Rets.pair p q, nex, s, hf, hg, hth => by
    rw [spreadS]
    refine Ret.bind (splitLS_keeps hf hg hth) fun x s1 P => ?_
    obtain ⟨hed, tel, o⟩ := x
    obtain ⟨k1, hf1, gh, gt, hsa, r1, oh, ot, eo, hb, -, -, -, -, hn, hlt⟩ := P
    dsimp only at gh gt hsa oh ot eo hb ⊢
    subst eo
    refine Ret.bind (spreadS_keeps q (nex := ⟨tel, jmp0 s.g.bo⟩) hf1 gt ⟨rfl, hb, hn, hlt⟩) fun y s2 Q => ?_
    obtain ⟨rt, ob⟩ := y
    obtain ⟨k2, hf2, r2, lt, bt, t2⟩ := Q
    dsimp only at r2 lt bt t2 ⊢
    refine Ret.bind (spreadS_keeps p (nex := ⟨hed, jmp0 ob⟩) hf2 (gh.across k2 r2 hsa) t2) fun z s3 H => ?_
    obtain ⟨rh, oc⟩ := z
    obtain ⟨k3, hf3, r3, lh, bh, t3⟩ := H
    dsimp only at r3 lh bh t3 ⊢
    have b1 := k1.g.keep.bo
    have b2 := k2.g.keep.bo
    refine Ret.pure ⟨(k1.trans k2).trans k3, hf3, fun l p' hp => ?_, ?_, ?_, t3⟩
    · have hl : l < s.g.bo := Nat.lt_of_not_le fun h => by rw [(hf l h).1] at hp; cases hp
      -- an entry of a half at a label that named a part before is at the label of an entry of the need
      have back : ∀ {es : List (LazyEnt LS)}, Origin s s1 nex.laz.ents es → HoonMap.get s1.sofp l = some p' →
          (∃ e ∈ es, e.o = l) → ∃ e ∈ nex.laz.ents, e.o = l := fun ho h1 ⟨e, he, heo⟩ => by
        rcases ho e he ⟨p', by rw [heo]; exact h1⟩ with h | ⟨e0, he0, h0⟩
        · omega
        · exact ⟨e0, he0, h0.trans heo⟩
      rcases r1 l p' hp with h1 | h1
      · rcases r2 l p' h1 with h2 | h2
        · rcases r3 l p' h2 with h3 | h3
          · exact Or.inl h3
          · exact Or.inr (back oh h1 h3)
        · exact Or.inr (back ot h1 h2)
      · exact Or.inr h1
    · show (rh ++ rt).length = p.size + q.size
      rw [List.length_append, lh, lt]
    · show s.g.bo ≤ oc; omega

/-- A list of as many registers as the shape has leaves has a head. -/
theorem lest_ret {ret : Rets} {regs : List Nat} (h : regs.length = ret.size) (g : Gen TM) :
    Ret (lest regs : CM TM (Nat × List Nat)) g (fun _ g' => g' = g) := by
  cases regs with
  | nil => have := rets_size_pos ret; rw [← h] at this; cases this
  | cons r rs => exact Ret.pure rfl

end Formalization.SkaModel.Total
