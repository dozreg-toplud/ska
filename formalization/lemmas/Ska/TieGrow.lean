import lemmas.Ska.FreshNJ
import lemmas.Ska.CompSimBodyLift
import lemmas.Ska.CompSixNextCond
import lemmas.Ska.RawStSixNext

/-!
# What `MeanTie` reads only grows: `TieKeep`, `TieGrow` (tracks W28k, C9f)

Moved here from `Ska/MeanRun.lean` (track W28k) by track C9f, so that the run calculus's neutral class
`NC` (`Ska/RawInvCLKURunS.lean`) carries `TieGrow` as a field (`NC.tg`): every neutral step keeps every
op definition (at another label or index) and every key of `cond`.

* `TieKeep g g'`, `TieGrow m` (from a state whose blocks are below `bo`, `LabLt`, as `FreshNJ`) and its
  laws: `ofSame`, `pure'`, `fail`, `crash`, `bindE`, `bind'`, `ite'`; the leaves `re'`, `oo'`, `get'`,
  `idM'`, `getCond'`, `setTag'`, `liftO'`; `tieGrow_proxy`, `tieGrow_emit`, `tieGrow_addOps` (W28k).
* **`tieGrow_ofSim`**: a step that keeps the old blocks (`FreshNJ`), does not read the bodies (`SimM`,
  `CompSimBody.lean`) and keeps `cond` (`KC`) keeps what `MeanTie` reads: run from the state with every
  body stripped (`simB_strip`), it puts the same ops in front of each old body.  Instances:
  `+sure-require-look`, `+kern`'s loop, the loops of `+split`, `+into` and `+copy`.
* `kc_splitLoop`, `kc_intoLoopL`, `kc_splitL`, `kc_intoL` (moved here from `RawInvCLKUKey.lean`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **What `MeanTie` reads of the state grows** (track W28k): every op definition stays one (at
another label or index; `OpDefd` of `MeanSafeOf.lean`, unfolded), every key of `cond` stays a key. -/
structure TieKeep (g g' : Comp.Gen Map) : Prop where
  ops : ∀ r, (∃ o i, DefSite g.blocks r (o, some i)) → ∃ o i, DefSite g'.blocks r (o, some i)
  cond : ∀ r, (HoonMap.get g.cond r).isSome = true → (HoonMap.get g'.cond r).isSome = true

theorem TieKeep.refl (g : Comp.Gen Map) : TieKeep g g := ⟨fun _ h => h, fun _ h => h⟩

theorem TieKeep.trans {g0 g1 g2 : Comp.Gen Map} (a : TieKeep g0 g1) (b : TieKeep g1 g2) : TieKeep g0 g2 :=
  ⟨fun r h => b.ops r (a.ops r h), fun r h => b.cond r (a.cond r h)⟩

/-- **A step that keeps what `MeanTie` reads** (track W28k), from a state whose blocks are below `bo`
(`LabLt`, as `FreshNJ`). -/
def TieGrow {α : Type} (m : CM Map α) : Prop :=
  ∀ g x g', LabLt g → m g = some (x, g') → TieKeep g g'

namespace TieGrow

theorem ofSame {α : Type} {m : CM Map α}
    (h : ∀ g x g', m g = some (x, g') → g'.blocks = g.blocks ∧ g'.cond = g.cond) : TieGrow m :=
  fun g x g' _ e => by
    obtain ⟨h1, h2⟩ := h g x g' e
    exact ⟨fun r hr => by rw [h1]; exact hr, fun r hr => by rw [h2]; exact hr⟩

theorem pure' {α : Type} (a : α) : TieGrow (pure a : CM Map α) :=
  ofSame fun g x g' e => by cases e; exact ⟨rfl, rfl⟩

theorem fail {α : Type} : TieGrow (fun _ => Option.none : CM Map α) := fun _ _ _ _ e => by cases e

theorem crash {α : Type} : TieGrow (crashM : CM Map α) := fail

/-- A bind whose second part keeps what `MeanTie` reads at every answer `E` of the first. -/
theorem bindE {α β : Type} {m : CM Map α} {f : α → CM Map β} {E : α → Prop} (hm : TieGrow m) (hl : FreshNJ m)
    (he : ∀ g x g', m g = some (x, g') → E x) (hf : ∀ a, E a → TieGrow (f a)) : TieGrow (m >>= f) := by
  intro g x g' L e
  simp only [bind, StateT.bind] at e
  obtain ⟨⟨a, g1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp e
  exact (hm g a g1 L e1).trans (hf a (he g a g1 e1) g1 x g' (hl g a g1 L e1).2.1 e2)

theorem bind' {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : TieGrow m) (hl : FreshNJ m)
    (hf : ∀ a, TieGrow (f a)) : TieGrow (m >>= f) :=
  bindE (E := fun _ => True) hm hl (fun _ _ _ _ => trivial) fun a _ => hf a

theorem ite' {α : Type} (c : Prop) [Decidable c] {a b : CM Map α} (ha : TieGrow a) (hb : TieGrow b) :
    TieGrow (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem re' : TieGrow (re : CM Map Nat) := ofSame fun g x g' e => by rw [re_apply] at e; cases e; exact ⟨rfl, rfl⟩
theorem oo' : TieGrow (oo : CM Map Nat) := ofSame fun g x g' e => by cases e; exact ⟨rfl, rfl⟩
theorem get' : TieGrow (get : CM Map (Comp.Gen Map)) := ofSame fun g x g' e => by rw [get_apply] at e; cases e; exact ⟨rfl, rfl⟩
theorem idM' : TieGrow (idM : CM Map Nat) := ofSame fun g x g' e => by cases e; exact ⟨rfl, rfl⟩
theorem getCond' : TieGrow (getCond : CM Map (Map (Nat × List Nat))) := ofSame fun g x g' e => by cases e; exact ⟨rfl, rfl⟩
theorem setTag' (o : Nat) (region : List Nat) : TieGrow (setTag o region : CM Map Unit) :=
  ofSame fun g x g' e => by cases e; split <;> exact ⟨rfl, rfl⟩
theorem liftO' {α : Type} (x : Option α) : TieGrow (liftO x : CM Map α) := ofSame fun g a g' e => by
  obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp e
  cases e; exact ⟨rfl, rfl⟩

end TieGrow

/-- **`+proxy` keeps what `MeanTie` reads**: a new key of `cond`. -/
theorem tieGrow_proxy (r o : Nat) : TieGrow (proxy r o : CM Map Nat) := by
  intro g x g' _ e
  unfold proxy at e
  simp only at e
  split at e
  · cases e; exact ⟨fun _ h => h, fun _ h => h⟩
  · obtain ⟨tag, -, e'⟩ := Option.map_eq_some_iff.mp e
    cases e'
    refine ⟨fun _ h => h, fun y hy => ?_⟩
    simp only [HoonMap.get_put]
    split
    · rfl
    · exact hy

/-- **`+emit` keeps what `MeanTie` reads**: it writes at `bo`, where no block is. -/
theorem tieGrow_emit (b : Blob) : TieGrow (emit b : CM Map Nat) := by
  intro g x g' L e
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨o, i, b0, op, hb, hi, hd⟩ := hr
    exact ⟨o, i, b0, op, by rw [emit_get e (L o b0 hb)]; exact hb, hi, hd⟩
  · obtain ⟨-, rfl⟩ := emit_lab e
    exact hr

/-- **`+add-ops` keeps what `MeanTie` reads**: the ops of its block move up by the prepended ones. -/
theorem tieGrow_addOps (o : Nat) (A : List Pole) : TieGrow (addOps o A : CM Map Unit) := by
  intro g x g' _ e
  unfold addOps at e
  split at e
  · cases e; exact TieKeep.refl g
  · obtain ⟨b0, hb0, e'⟩ := Option.map_eq_some_iff.mp e
    cases e'
    refine ⟨fun r hr => ?_, fun _ h => h⟩
    obtain ⟨k, i, b, op, hb, hi, hd⟩ := hr
    by_cases hk : k = o
    · subst hk
      rw [hb0] at hb; cases hb
      refine ⟨k, A.length + i, { b0 with body := A ++ b0.body }, op, by simp [HoonMap.get_put], ?_, hd⟩
      rw [List.getElem?_append_right (by omega)]
      simpa using hi
    · exact ⟨k, i, b, op, by simp [HoonMap.get_put, hk, hb], hi, hd⟩

/-- **A step that keeps the old blocks, reads no body and keeps `cond` keeps what `MeanTie` reads**
(track C9f): run from the state with every body stripped (`simB_strip` at the keys of the blocks, all
below `bo` by `LabLt`), `SimM` gives the real state after the step as the stripped one with each old
body appended, so an op at index `i` of an old body is at index `pre.length + i` of the new one. -/
theorem tieGrow_ofSim {α : Type} {m : CM Map α} (hf : FreshNJ m) (hs : SimM m) (hc : KC m) : TieGrow m := by
  intro g x g' L e
  have hX : ∀ o ∈ HoonMapKeys.keys g.blocks, o < g.bo := fun o ho => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((HoonMapKeys.mem_keys _ _).mp ho)
    exact L o b hb
  obtain ⟨g1, -, sb⟩ := hs.sim _ g _ x g' (simB_strip hX) e
  obtain ⟨-, -, hsame, -⟩ := hf g x g' L e
  refine ⟨fun r ⟨o, i, b, op, hb, hi, hd⟩ => ?_, fun r h => by rw [hc.keep g x g' e]; exact h⟩
  obtain ⟨b', hb', -, -⟩ := (hsame o (L o b hb)).1 b hb
  have hk := sb.blocks o
  have hmem : o ∈ HoonMapKeys.keys g.blocks := (HoonMapKeys.mem_keys _ _).mpr (by rw [hb]; rfl)
  have hbd : stripBd (HoonMapKeys.keys g.blocks) g o = b.body := by simp [stripBd, hmem, hb]
  rw [hb', hbd] at hk
  cases h1 : HoonMap.get g1.blocks o with
  | none => rw [h1] at hk; cases hk
  | some b1 =>
    rw [h1] at hk
    simp only [Option.map_some, Option.some.injEq] at hk
    refine ⟨o, b1.body.length + i, b', op, hb', ?_, hd⟩
    rw [hk]
    simp only [addBody]
    rw [List.getElem?_append_right (by omega)]
    simpa using hi

/-! ## `+split`'s and `+into`'s loops keep `cond` (moved here from `RawInvCLKUKey.lean`) -/

mutual
theorem kc_splitLoop : ∀ (laz : Lazy S) (o : Nat), KC (splitLoop laz o : CM Map (Lazy S × Lazy S))
  | mk s f b, o => by
    rw [splitLoop]
    refine KC.bind' (kc_splitSure _ _) fun x => ?_
    obtain ⟨sh, st⟩ := x
    exact KC.ite' _ (KC.pure' _) (KC.bind' (kc_splitForks f) fun y => KC.bind' (kc_splitBonds b) fun z => KC.pure' _)

theorem kc_splitForks : ∀ (f : List (ForkE S)), KC (splitForks f : CM Map (List (ForkE S) × List (ForkE S)))
  | [] => by rw [splitForks]; exact KC.pure' _
  | ((oy, y), (on, n)) :: rest => by
    rw [splitForks]
    exact KC.bind' (kc_splitLoop y oy) fun _ => KC.bind' (kc_splitLoop n on) fun _ =>
      KC.bind' (kc_splitForks rest) fun _ => KC.pure' _

theorem kc_splitBonds : ∀ (b : List (Nat × Lazy S)), KC (splitBonds b : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S)))
  | [] => by rw [splitBonds]; exact KC.pure' _
  | (o, l) :: rest => by
    rw [splitBonds]
    exact KC.bind' (kc_splitLoop l o) fun _ => KC.bind' (kc_splitBonds rest) fun _ => KC.pure' _
end

mutual
theorem kc_intoLoopL (axe : Nat) : ∀ (laz : Lazy S) (o : Nat), KC (intoLoopL axe laz o : CM Map (Lazy S × Lazy S))
  | mk s f b, o => by
    rw [intoLoopL]
    refine KC.bind' (kc_intoSure _ _ _) fun x => ?_
    obtain ⟨sh, st⟩ := x
    exact KC.ite' _ (KC.pure' _) (KC.bind' (kc_intoForks axe f) fun y => KC.bind' (kc_intoBonds axe b) fun z => KC.pure' _)

theorem kc_intoForks (axe : Nat) : ∀ (f : List (ForkE S)), KC (intoForks axe f : CM Map (List (ForkE S) × List (ForkE S)))
  | [] => by rw [intoForks]; exact KC.pure' _
  | ((oy, y), (on, n)) :: rest => by
    rw [intoForks]
    exact KC.bind' (kc_intoLoopL axe y oy) fun _ => KC.bind' (kc_intoLoopL axe n on) fun _ =>
      KC.bind' (kc_intoForks axe rest) fun _ => KC.pure' _

theorem kc_intoBonds (axe : Nat) : ∀ (b : List (Nat × Lazy S)),
    KC (intoBonds axe b : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S)))
  | [] => by rw [intoBonds]; exact KC.pure' _
  | (o, l) :: rest => by
    rw [intoBonds]
    exact KC.bind' (kc_intoLoopL axe l o) fun _ => KC.bind' (kc_intoBonds axe rest) fun _ => KC.pure' _
end

theorem kc_splitL (nex : NextL S) : KC (splitL nex : CM Map (Lazy S × Lazy S × Nat)) := by
  unfold splitL
  exact KC.bind' (KC.emit' _) fun _ => KC.bind' (kc_splitLoop _ _) fun _ => KC.pure' _

theorem kc_intoL (nex : NextL S) (axe : Nat) : KC (intoL nex axe : CM Map (Lazy S × Lazy S × Nat)) := by
  unfold intoL
  exact KC.bind' (KC.emit' _) fun _ => KC.bind' (kc_intoLoopL _ _ _) fun _ => KC.pure' _

/-! ## The loops of the run in the class (`tieGrow_ofSim`) -/

theorem tieGrow_sureRequireLook (sur : Sure S) : TieGrow (sureRequireLook sur : CM Map Need) :=
  tieGrow_ofSim (FreshNJ.ofQM (qm_sureRequireLook sur)) (simM_sureRequireLook sur) (kc_sureRequireLook sur)

theorem tieGrow_kernLoop (r : Nat) (ned : Need) (ops : List Pole) : TieGrow (kernLoop r ned ops : CM Map (List Pole)) :=
  tieGrow_ofSim (FreshNJ.ofQM (qm_kernLoop r ned ops)) (simM_kernLoop r ned ops) (kc_kernLoop r ned ops)

theorem tieGrow_splitLoop (l : Lazy S) (o : Nat) : TieGrow (splitLoop l o : CM Map (Lazy S × Lazy S)) :=
  tieGrow_ofSim (FreshNJ.ofQM (qm_splitLoop l o)) (simM_splitLoop l o) (kc_splitLoop l o)

theorem tieGrow_intoLoopL (axe : Nat) (l : Lazy S) (o : Nat) : TieGrow (intoLoopL axe l o : CM Map (Lazy S × Lazy S)) :=
  tieGrow_ofSim (FreshNJ.ofQM (qm_intoLoopL axe l o)) (simM_intoLoopL axe l o) (kc_intoLoopL axe l o)

theorem tieGrow_copyLazyL (o : Nat) (a b : Lazy S) : TieGrow (copyLazyL o a b : CM Map (Lazy S)) :=
  tieGrow_ofSim (FreshNJ.ofQM (qm_copyLazyL o a b)) (simM_copyLazyL o a b) (kc_copyLazyL o a b)

#check @TieKeep
#check @TieGrow
#check @TieGrow.bindE
#check @TieGrow.bind'
#check @tieGrow_ofSim
#check @tieGrow_sureRequireLook
#check @tieGrow_kernLoop
#check @tieGrow_splitLoop
#check @tieGrow_intoLoopL
#check @tieGrow_copyLazyL
#print axioms tieGrow_ofSim

end Raw
end SkaModel
end Formalization
