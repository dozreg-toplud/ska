import lemmas.Total.RetSplit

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

/-- `+set-tag` returns: the label has a tag afterwards. -/
theorem setTag_retT (o : Nat) (region : List Nat) (g : Gen TM) :
    Ret (setTag o region : CM TM Unit) g (fun _ g' => KeepsR g g' ∧ Tag g' o ∧ g'.bo = g.bo) := by
  by_cases hd : g.drop = true
  · exact ⟨(), g, by simp [setTag, hd], KeepsR.refl g, Or.inl hd, rfl⟩
  · refine ⟨(), { g with tags := HoonMap.put g.tags o region }, by simp [setTag, hd],
      ⟨⟨rfl, fun _ h => h, fun o' h => ?_, Nat.le_refl _⟩, Nat.le_refl _⟩, Or.inr ?_, rfl⟩
    · show (HoonMap.get (HoonMap.put g.tags o region) o').isSome = true
      rw [HoonMap.get_put]
      split
      · rfl
      · exact h
    · show (HoonMap.get (HoonMap.put g.tags o region) o).isSome = true
      rw [HoonMap.get_put, if_pos rfl]
      rfl

/-- **`+past` returns** where `+hinted` of the formula is defined: the need as it was, or its sure part as the
entry of the new block `bo-gen`, which has a tag. -/
theorem pastL_ret {cod : Bell → Option Bool} {nom : Nomm} (hh : ∃ b, hinted cod nom = some b) (nex : NextL LS)
    (region : List Nat) (g : Gen TM) :
    Ret (pastL cod nex nom region : CM TM (NextL LS)) g (fun r g' => KeepsR g g' ∧ (r = nex ∨
      (r = ⟨⟨Sure.bunt, ⟨g.bo, [], nex.laz.sure⟩ :: nex.laz.ents⟩, jmp0 g.bo⟩ ∧ Blk g' g.bo ∧ Tag g' g.bo ∧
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
      refine Ret.bind (emit_retB _ g) fun o g1 h1 => ?_
      obtain ⟨k1, eo, eb, hbo⟩ := h1
      subst eo
      refine Ret.bind (setTag_retT g.bo region g1) fun _ g2 h2 => ?_
      obtain ⟨k2, ht, hbo2⟩ := h2
      exact Ret.pure ⟨k1.trans k2, Or.inr ⟨rfl, eb.keep k2.keep, ht, by rw [hbo2, hbo]⟩⟩

/-- **`+past` keeps the clauses**: from a state with `Fresh` and a need with `GoalOK` it returns where `+hinted`
of the formula is defined; `sofp.gen` is the same; the need handed back has `GoalOK`; it is the need as it was,
or its sure part as the one new entry, at the old `bo-gen`. -/
theorem pastL_keeps {cod : Bell → Option Bool} {nom : Nomm} (hh : ∃ b, hinted cod nom = some b) {nex : NextL LS}
    (region : List Nat) {s : GenSf TM} (hf : Fresh s) (hg : GoalOK s nex.laz) :
    Ret (Comp.liftS (pastL cod nex nom region) : CMS TM (NextL LS)) s (fun r s' => KeepsL s s' ∧
      GoalOK s' r.laz ∧ (r = nex ∨
        (r = ⟨⟨Sure.bunt, ⟨s.g.bo, [], nex.laz.sure⟩ :: nex.laz.ents⟩, jmp0 s.g.bo⟩ ∧
          s'.g.bo = s.g.bo + 1))) := by
  refine (Ret.liftS (pastL_ret hh nex region s.g).eqn).mono fun r s' h => ?_
  obtain ⟨⟨⟨kR, hcase⟩, eqn⟩, hsoft, hsofp⟩ := h
  have kl : KeepsL s s' := ⟨kR, hsofp, fun _ c hc => ⟨c, by rw [hsoft]; exact hc, rfl⟩⟩
  have hg' : GoalOK s' nex.laz := hg.keepF kl.keepsM.keepsF fun e he p hp => by rw [hsofp]; exact hp
  rcases hcase with hr | ⟨hr, hb, ht, hbo⟩
  · rw [hr]
    exact ⟨kl, hg', Or.inl rfl⟩
  · have hn : HoonMap.get s'.sofp s.g.bo = none := by rw [hsofp]; exact hf _ (Nat.le_refl _)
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
