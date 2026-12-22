import lemmas.Total.RetSplit

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Track TOT, run three: `+past` keeps the clauses

`+past` (Hoon line 5839, model `pastL`) has ONE crash site: `+hinted` of the formula, which takes
`pure:(~(got by cod) b)` of every direct callee `b` of the formula.  So it returns when `+hinted` is defined
(`hh`): a fact of the formula and the code table, not of the state.  When the sure part of the need asks
something and the formula is hinted, the sure part becomes the entry of a new block with the tag of the region:
that block is `bo-gen`, which names no part (`Fresh`), so the entry is no soft label, it has a block and a tag,
and it shares its label with no other entry.
-/

set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-- `+set-tag` returns at a label made since the state `g0`: the label has a tag afterwards, and the frame from
`g0` goes on (a tag is put only at a label made by the step, `Keeps.untag`). -/
theorem setTag_retT {g0 g : Gen TM} (k : KeepsR g0 g) (o : Nat) (region : List Nat) (h0 : g0.bo ≤ o)
    (h1 : o < g.bo) :
    Ret (setTag o region : CM TM Unit) g (fun _ g' => KeepsR g0 g' ∧ Tag g' o ∧ g'.bo = g.bo ∧
      g'.re = g.re ∧ (∀ x, Blk g x → Blk g' x) ∧ (∀ x, Tag g x → Tag g' x)) := by
  by_cases hd : g.drop = true
  · exact ⟨(), g, by simp [setTag, hd], k, Or.inl hd, rfl, rfl, fun _ h => h, fun _ h => h⟩
  · have tg : ∀ o', (HoonMap.get g.tags o').isSome = true →
        (HoonMap.get (HoonMap.put g.tags o region) o').isSome = true := fun o' h => by
      rw [HoonMap.get_put]
      split
      · rfl
      · exact h
    refine ⟨(), { g with tags := HoonMap.put g.tags o region }, by simp [setTag, hd],
      ⟨⟨k.keep.drop, k.keep.blk, fun o' h => tg o' (k.keep.tag o' h), k.keep.bo, fun o' b t ho hb hf => ?_,
        fun o' ho hn => ?_, k.keep.term, fun o' b ho hb hp => k.keep.par o' b ho hb hp,
        fun o' ho hj => k.keep.low o' ho (by
          obtain ⟨k', b, t, hk, hb, hf, et, hn⟩ := hj
          refine ⟨k', b, t, hk, hb, hf, et, ?_⟩
          have hn' : HoonMap.get (HoonMap.put g.tags o region) k' = none := hn
          rw [HoonMap.get_put] at hn'
          split at hn'
          · cases hn'
          · exact hn')⟩, k.re⟩, Or.inr ?_, rfl, rfl, fun x h => h, fun x h => h.imp id (tg x)⟩
    · obtain ⟨b', t', hb', hf', h', hp'⟩ := k.keep.hop o' b t ho hb hf
      exact ⟨b', t', hb', hf', h'.imp id (tg o'), hp'⟩
    · show HoonMap.get (HoonMap.put g.tags o region) o' = none
      have hbo : ({ g with tags := HoonMap.put g.tags o region } : Gen TM).bo = g.bo := rfl
      rw [HoonMap.get_put, if_neg (by rw [hbo] at ho; omega)]
      exact k.keep.untag o' (by rw [hbo] at ho; exact ho) hn
    · show (HoonMap.get (HoonMap.put g.tags o region) o).isSome = true
      rw [HoonMap.get_put, if_pos rfl]
      rfl

/-- **`+past` returns** where `+hinted` of the formula is defined: the need as it was, or its sure part as the
entry of the new block `bo-gen`, which has a tag. -/
theorem pastL_ret {cod : Bell → Option Bool} {nom : Nomm} (hh : ∃ b, hinted cod nom = some b) (nex : NextL LS)
    (region : List Nat) (g : Gen TM) (hth : FinB g ⟨[], [], Termin.hop nex.th⟩) :
    Ret (pastL cod nex nom region : CM TM (NextL LS)) g (fun r g' => KeepsR g g' ∧ (r = nex ∨
      (r = ⟨⟨Sure.bunt, ⟨g.bo, [], nex.laz.sure⟩ :: nex.laz.ents⟩, jmp0 g.bo⟩ ∧ Blk g' g.bo ∧ PlainOK g' g.bo ∧
        g'.bo = g.bo + 1))) := by
  unfold pastL
  by_cases he : sureEmpty nex.laz.sure = true
  · rw [if_pos he]
    exact Ret.pure ⟨KeepsR.refl g, Or.inl rfl⟩
  · rw [if_neg he]
    obtain ⟨b, hb⟩ := hh
    rw [hb]
    cases b with
    | false => exact Ret.pure ⟨KeepsR.refl g, Or.inl rfl⟩
    | true =>
      refine Ret.bind (emit_retB _ g hth).eqn fun o g1 h1 => ?_
      obtain ⟨⟨k1, eo, eb, hbo⟩, e1⟩ := h1
      subst eo
      refine Ret.bind (setTag_retT k1 g.bo region (Nat.le_refl _) (by omega)).eqn fun _ g2 h2 => ?_
      obtain ⟨⟨k2, ht, hbo2, -, hb2, -⟩, e2⟩ := h2
      exact Ret.pure ⟨k2, Or.inr ⟨rfl, hb2 _ eb, plainOK_lazy e1 e2 rfl rfl, by rw [hbo2, hbo]⟩⟩

/-- **`+past` keeps the clauses**: from a state with `Fresh` and a need with `GoalOK` it returns where `+hinted`
of the formula is defined; `sofp.gen` is the same; the need handed back has `GoalOK`; it is the need as it was,
or its sure part as the one new entry, at the old `bo-gen`. -/
theorem pastL_keeps {cod : Bell → Option Bool} {nom : Nomm} (hh : ∃ b, hinted cod nom = some b) {nex : NextL LS}
    (region : List Nat) {s : GenSf TM} (hf : Fresh s) (hg : GoalOK s nex.laz) (hth : ThOK s nex.th) :
    Ret (Comp.liftS (pastL cod nex nom region) : CMS TM (NextL LS)) s (fun r s' => KeepsL s s' ∧
      GoalOK s' r.laz ∧ (r = nex ∨
        (r = ⟨⟨Sure.bunt, ⟨s.g.bo, [], nex.laz.sure⟩ :: nex.laz.ents⟩, jmp0 s.g.bo⟩ ∧
          s'.g.bo = s.g.bo + 1))) := by
  refine (Ret.liftS (pastL_ret hh nex region s.g hth.hop).eqn).mono fun r s' h => ?_
  obtain ⟨⟨⟨kR, hcase⟩, eqn⟩, hsoft, hsofp⟩ := h
  have kl : KeepsL s s' := ⟨kR, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
  have hg' : GoalOK s' nex.laz := hg.keepF kl.keepsM.keepsF fun e he p hp => by rw [hsofp]; exact hp
  rcases hcase with hr | ⟨hr, hb, ht, hbo⟩
  · rw [hr]
    exact ⟨kl, hg', Or.inl rfl⟩
  · have hn : HoonMap.get s'.sofp s.g.bo = none := by rw [hsofp]; exact (hf _ (Nat.le_refl _)).1
    have hne : sureEmpty nex.laz.sure = false := by
      rcases pastL_law eqn with e | ⟨_, e⟩
      · have e2 : nex.laz.ents = ⟨s.g.bo, [], nex.laz.sure⟩ :: nex.laz.ents :=
          congrArg (fun x : NextL LS => x.laz.ents) (e.symm.trans hr)
        exact absurd (congrArg List.length e2) (by simp)
      · exact e
    rw [hr]
    refine ⟨kl, ⟨fun h => HoonSet.mem_empty 0 h,
      ⟨by simp [Sure.bunt, flattenNeed], fun x hx => by simp [Sure.bunt, flattenNeed] at hx⟩,
      ⟨fun e he => ?_, ?_⟩, fun e he => ?_, fun e he => ?_, hg.tidy.past hne hg.old⟩, Or.inr ⟨rfl, hbo⟩⟩
    · rcases List.mem_cons.1 he with he | he
      · rw [he]
        exact ⟨hg'.look, hg'.regs, ⟨fun _ => hb, fun sp hsp => by rw [hn] at hsp; cases hsp⟩,
          fun sp hsp => by rw [hn] at hsp; cases hsp⟩
      · exact hg'.ents.1 e he
    · exact List.pairwise_cons.2 ⟨fun e2 _ _ => hn, hg'.ents.2⟩
    · rcases List.mem_cons.1 he with he | he
      · rw [he]
        show s.g.bo < s'.g.bo
        omega
      · exact hg'.old e he
    · rcases List.mem_cons.1 he with he | he
      · rw [he]
        exact ⟨fun _ => ht, fun p hp => by rw [hn] at hp; cases hp⟩
      · exact hg'.tag e he

end Formalization.SkaModel.Total
