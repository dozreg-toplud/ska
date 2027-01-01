import proofs.Sound.Optimizer.OptRets
import proofs.Sound.Optimizer.OptHopsSim
import proofs.Sound.Optimizer.OptMiddleBlocks
import proofs.Sound.Optimizer.OptDead
import proofs.Sound.Optimizer.OptTrimSim
import proofs.Sound.Optimizer.OptAliasModel

/-!
# Every pass keeps the clause of products in parts

`RetsWf R s bl`: in every block the `%rtl` ops stand right behind their calls and the end fits the shape `s` of
the function.  Here, pass by pass, by the text of the pass:

* `+remove-hops` (`hops_retsWf`): a merged block is the body, the moves of the hop and the next body in one list,
  and it ends as the last block of the chain;
* `+remove-useless-branching` (`rub_retsWf`): the epilogue is `%equ` or `%lob`, the new end a hop;
* `+remove-empty-middle` (`mid_retsWf`): only the targets of jumps change;
* `+trim-trace-hints` (`trim_retsWf`): hint ops are dropped;
* `+remove-dead-code` (`dead_retsWf`): ops that `+get-reg-safe-assignment` names are dropped, and it names no
  call and no `%rtl`;
* `+alias` (`alias_retsWf`): an op that is kept is the op with its registers renamed, a call and a `%rtl` are
  always kept, and an end that is kept keeps its callee and its shape.

`+switch-chains` is in `OptSwitchRets.lean`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map]

/-! ## `+remove-hops` -/

/-- The tail of a merged chain is a well-formed body, and the chain ends as one of its blocks. -/
theorem MTail.rets {R : Shapes} {s : Rets} {bl : Map Blob} {rev : Map (List Nat)} (hw : RetsWf R s bl) {o : Nat}
    {b : Blob} {T : List Pole} {F : Termin} (hm : MTail bl rev o b T F) (hf : retsFin R s b.fin = true) :
    rtlGo R 1 0 T = true ∧ retsFin R s F = true := by
  induction hm with
  | stop => exact ⟨by simp [rtlGo], hf⟩
  | @link o b t b1 ops T F _ _ hb1 hseg _ ih =>
    obtain ⟨h1, h2⟩ := ih (hw _ _ hb1).2
    refine ⟨?_, h2⟩
    rw [List.append_assoc]
    refine rtlGo_append R ops 1 0 _ (rtlGo_plain R ops 1 fun p hp => ?_)
      (rtlGo_append R b1.body 1 0 T (hw _ _ hb1).1 h1)
    rcases hopSeg_movOps hseg p hp with ⟨n, d, rfl⟩ | ⟨s', d, rfl⟩ <;> rfl

/-- **`+remove-hops` keeps the clause.** -/
theorem hops_retsWf {R : Shapes} {s : Rets} {fuel : Nat} {bl : Map Blob} {rev : Map (List Nat)} {topo : List Nat}
    {ch : Bool} {bl' : Map Blob} (hn : topo.Nodup) (h0 : topo.head? = some 0)
    (h : removeHops fuel bl rev topo = some (ch, bl')) (hw : RetsWf R s bl) : RetsWf R s bl' := by
  intro o m hm
  obtain ⟨b, T, F, hb, hmt, rfl⟩ := (hops_blocks hn h0 h).back o m hm
  obtain ⟨h1, h2⟩ := hmt.rets hw (hw o b hb).2
  exact ⟨rtlGo_append R b.body 1 0 T (hw o b hb).1 h1, h2⟩

section
variable [MapKeys Map]

/-! ## `+remove-useless-branching` -/

/-- **`+remove-useless-branching` keeps the clause.** -/
theorem rub_retsWf {R : Shapes} {s : Rets} {bl bl' : Map Blob} {ch : Bool}
    (h : removeUselessBranching bl = some (ch, bl')) (hw : RetsWf R s bl) : RetsWf R s bl' := by
  intro o m hm
  obtain ⟨b, e, hb, he, rfl⟩ := (rub_blocks h).back hm
  rcases rubFin_cases he with rfl | ⟨z, o', nz, -, -, -, -, h2, hf⟩
  · refine ⟨?_, (hw o b hb).2⟩
    show rtlGo R 1 0 (b.body ++ []) = true
    rw [List.append_nil]; exact (hw o b hb).1
  · refine ⟨rtlGo_append R b.body 1 0 e.1 (hw o b hb).1 ?_, ?_⟩
    · rcases hf with ⟨s', -, h⟩ | ⟨s', -, h⟩ | ⟨l, r, -, h⟩ | ⟨s', -, h⟩ <;> rw [h] <;> simp [rtlGo]
    · show retsFin R s e.2 = true
      rw [h2]; rfl

/-! ## `+remove-empty-middle` -/

/-- The new end of a block is of the kind of the old one: only the targets of jumps change. -/
theorem middleFin_retsFin {bl : Map Blob} {rd : Nat → List Nat} {fuel : Nat} {f f' : Termin}
    (h : middleFin bl rd fuel f = some f') (R : Shapes) (s : Rets) : retsFin R s f' = retsFin R s f := by
  cases f <;> simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at h
  all_goals first
    | (subst h; rfl)
    | (obtain ⟨z', -, o', -, rfl⟩ := h; rfl)
    | (obtain ⟨t', -, rfl⟩ := h; rfl)

/-- **`+remove-empty-middle` keeps the clause.** -/
theorem mid_retsWf {R : Shapes} {s : Rets} {fuel : Nat} {bl bl' : Map Blob} {ch : Bool}
    (h : removeEmptyMiddle fuel bl = some (ch, bl')) (hw : RetsWf R s bl) : RetsWf R s bl' := by
  intro o m hm
  obtain ⟨b, f', hb, hf', rfl⟩ := (mid_blocks h).back hm
  refine ⟨(hw o b hb).1, ?_⟩
  show retsFin R s f' = true
  rw [middleFin_retsFin hf']; exact (hw o b hb).2

/-! ## `+trim-trace-hints` -/

/-- **`+trim-trace-hints` keeps the clause.** -/
theorem trim_retsWf {R : Shapes} {s : Rets} {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)}
    {bl' : Map Blob} (h : trimTraceHints bl topo rev = some bl') (hw : RetsWf R s bl) : RetsWf R s bl' := by
  obtain ⟨M, hM, hdrop⟩ := trimTraceHints_mask h
  intro o m hm
  rw [hM] at hm
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hm
  exact ⟨rtlGo_thin R (Thin.mfilt b.body (M o) fun k q hk hq => opCls_plain (hdrop o b k q hb hk hq).1) 1 0
    (hw o b hb).1, (hw o b hb).2⟩

end

/-! ## `+remove-dead-code` -/

/-- An op that `+get-reg-safe-assignment` names is no call and no `%rtl`. -/
theorem safeAssign_plain {op : Pole} {d : Nat} (h : safeAssign op = some d) : opCls op = OpCls.plain := by
  cases op <;> first | rfl | simp [safeAssign] at h

/-- The inner loop of `+remove-dead-code` thins the body. -/
theorem deadBody_thin : ∀ (l nb : List Pole) (saw : List Nat) (nb0 : List Pole), Thin nb0 nb →
    Thin (l.reverse ++ nb0) (deadBody l nb saw).1
  | [], nb, saw, nb0, h => h
  | op :: rest, nb, saw, nb0, h => by
    rw [List.reverse_cons, List.append_assoc]
    show Thin (rest.reverse ++ op :: nb0) _
    unfold deadBody
    cases hs : safeAssign op with
    | none => exact deadBody_thin rest (op :: nb) _ (op :: nb0) (Thin.keep rfl h)
    | some d =>
      simp only
      split
      · exact deadBody_thin rest (op :: nb) _ (op :: nb0) (Thin.keep rfl h)
      · exact deadBody_thin rest nb saw (op :: nb0) (Thin.drop (safeAssign_plain hs) h)

/-- Every block of `m` thins the body of the block of `bl` at its label and has its end. -/
def ThinOf (bl m : Map Blob) : Prop :=
  ∀ k b', HoonMap.get m k = some b' → ∃ b, HoonMap.get bl k = some b ∧ Thin b.body b'.body ∧ b'.fin = b.fin

theorem deadFold_thin (bl : Map Blob) : ∀ (l : List Nat) (acc r : Map Blob × List Nat),
    l.foldlM (fun (acc : Map Blob × List Nat) o =>
      (HoonMap.get bl o).map fun b =>
        let r := deadBody b.body.reverse [] (finRegs b.fin ++ acc.2)
        (HoonMap.put acc.1 o { b with body := r.1 }, r.2)) acc = some r →
    ThinOf bl acc.1 → ThinOf bl r.1
  | [], acc, r, h, hs => by
    simp only [List.foldlM_nil] at h
    cases h
    exact hs
  | o :: l, acc, r, h, hs => by
    rw [List.foldlM_cons] at h
    obtain ⟨acc1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h1
    refine deadFold_thin bl l _ r h fun k b' hb' => ?_
    simp only [HoonMap.get_put] at hb'
    split at hb'
    · rename_i e; subst e; cases hb'
      refine ⟨b, hb, ?_, rfl⟩
      have := deadBody_thin b.body.reverse [] (finRegs b.fin ++ acc.2) [] Thin.nil
      rw [List.reverse_reverse, List.append_nil] at this
      exact this
    · exact hs k b' hb'

/-- **`+remove-dead-code` keeps the clause.** -/
theorem dead_retsWf {R : Shapes} {s : Rets} {bl bl' : Map Blob} {revTopo : List Nat}
    (h : removeDeadCode bl revTopo = some bl') (hw : RetsWf R s bl) : RetsWf R s bl' := by
  unfold removeDeadCode at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  have ht := deadFold_thin bl revTopo _ r hr (fun k b' hb' => by
    simp only [HoonMap.get_empty] at hb'; cases hb')
  intro o m hm
  obtain ⟨b, hb, hthin, hfin⟩ := ht o m hm
  exact ⟨rtlGo_thin R hthin 1 0 (hw o b hb).1, by show retsFin R s m.fin = true; rw [hfin]; exact (hw o b hb).2⟩

/-! ## `+alias` -/

/-- Reads the answer of one op or one end of `+alias` off the equation `h`, branch by branch. -/
syntax "alias_go" tactic : tactic
set_option hygiene false in
macro_rules
  | `(tactic| alias_go $fin:tactic) => `(tactic| first
    | (cases h; done)
    | (simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h; alias_go $fin)
    | (obtain ⟨_, _, h⟩ := h; alias_go $fin)
    | (split at h <;> alias_go $fin)
    | ($fin:tactic))

/-- An op that `+alias` keeps has the class of the op it came from. -/
theorem aliasOp_cls {pick : List Nat → Nat} {st : ABody} {p : Pole} {r : Option Pole × ABody}
    (h : aliasOp pick st p = some r) : ∀ p' ∈ r.1.toList, opCls p' = opCls p := by
  intro p' hp'
  cases p <;> simp only [aliasOp] at h <;>
    alias_go (cases h; simp at hp'; first | done | (subst hp'; rfl))

/-- `+alias` drops no call and no `%rtl`. -/
theorem aliasOp_cls_none {pick : List Nat → Nat} {st : ABody} {p : Pole} {r : Option Pole × ABody}
    (h : aliasOp pick st p = some r) (hn : r.1 = none) : opCls p = OpCls.plain := by
  cases p <;> first | rfl | (simp only [aliasOp, Option.some.injEq] at h; subst h; cases hn)

/-- The body after `+alias` thins the body before. -/
theorem aliasBody_thin (pick : List Nat → Nat) : ∀ (l : List Pole) (st : ABody) (r : List Pole × ABody),
    aliasBody pick l st = some r → Thin l r.1
  | [], st, r, h => by
    simp only [aliasBody, Option.some.injEq] at h
    subst h; exact Thin.nil
  | op :: l, st, r, h => by
    simp only [aliasBody, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨r1, h1, r2, h2, rfl⟩ := h
    have ih := aliasBody_thin pick l r1.2 r2 h2
    cases hq : r1.1 with
    | none => simpa [hq] using Thin.drop (aliasOp_cls_none h1 hq) ih
    | some q =>
      have hc := aliasOp_cls h1 q (by rw [hq]; simp)
      simpa [hq] using Thin.keep hc ih

/-- The end after `+alias` fits the shape that the end before fits. -/
theorem aliasFin_retsFin {R : Shapes} {s : Rets} {old : Nat → Nat} {loc : AInfo} {rev : Nat → List Nat} {f : Bool}
    {o : Nat} {t : Termin} {r : Termin × (Nat → List Nat) × Bool} (h : aliasFin old loc rev f o t = some r)
    (hf : retsFin R s t = true) : retsFin R s r.1 = true := by
  cases t <;> simp only [aliasFin] at h <;>
    alias_go (cases h; first | rfl | exact hf | simpa [retsFin, aliasFold] using hf)

/-- One block of `+alias` keeps the clause of the blocks made so far. -/
theorem aliasBlock_retsWf {R : Shapes} {s : Rets} {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob}
    (hw : RetsWf R s bl) {g g' : AGen Map} {o : Nat} (h : aliasBlock pick nargs bl g o = some g')
    (hg : RetsWf R s g.new) : RetsWf R s g'.new := by
  unfold aliasBlock at h
  simp only at h
  split at h
  · obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hg
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨info, -, imms, -, b, hb, edges, -, loc0, -, rb, hrb, rf, hrf, rfl⟩ := h
    intro k b' hb'
    simp only [HoonMap.get_put] at hb'
    split at hb'
    · cases hb'
      exact ⟨rtlGo_thin R (aliasBody_thin pick _ _ _ hrb) 1 0 (hw o b hb).1, aliasFin_retsFin hrf (hw o b hb).2⟩
    · exact hg k b' hb'

theorem aliasWalk_retsWf {R : Shapes} {s : Rets} {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob}
    (hw : RetsWf R s bl) : ∀ (topo : List Nat) (g g' : AGen Map), aliasWalk pick nargs bl topo g = some g' →
    RetsWf R s g.new → RetsWf R s g'.new
  | [], g, g', h, hg => by
    simp only [aliasWalk, Option.some.injEq] at h
    subst h; exact hg
  | o :: topo, g, g', h, hg => by
    simp only [aliasWalk, Option.bind_eq_some_iff] at h
    obtain ⟨g1, h1, h⟩ := h
    exact aliasWalk_retsWf hw topo g1 g' h (aliasBlock_retsWf hw h1 hg)

/-- **`+alias` keeps the clause.** -/
theorem alias_retsWf {R : Shapes} {s : Rets} {pick : List Nat → Nat} {nargs : Nat} {bl bl' : Map Blob}
    {rev : Map (List Nat)} {topo : List Nat} {f : Bool} (h : aliasM pick nargs bl rev topo = some (f, bl'))
    (hw : RetsWf R s bl) : RetsWf R s bl' := by
  unfold aliasM at h
  obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  exact aliasWalk_retsWf hw topo _ g hg (fun k b hb => by simp only [HoonMap.get_empty] at hb; cases hb)

end Opt
end SkaModel
end Formalization
