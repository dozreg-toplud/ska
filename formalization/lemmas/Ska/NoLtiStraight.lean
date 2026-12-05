import lemmas.Ska.OptAliasLti
import lemmas.Ska.CompHintEq
import lemmas.Ska.SccLoopSoftTry

/-!
# `+to-straight` makes no `%lti` end (track O3, 2026-12-05)

Both paths of `toStraightF` fail on a block that ends in `%lti`: `chaseFin` on the renaming
path, `rewriteFin` on the map path.  So every block of a straight that `+to-straight` returns
has another end.

* `chaseFin_noLti`, `rewriteFin_noLti`: an end either function returns is not `%lti`.
* **`toStraightF_noLti`**: `toStraightF cond blocks ned o = some c → Opt.NoLti c.blocks`, with
  no premise on `blocks` (through the one-sided fold invariant `foldlBind_inv`).
* The finish forms, one line each: `finishLUCH_noLti`, `finishLFC_noLti`, `finPes_noLti`,
  `finishLFCS2_noLti` (the soft finish ends in `finPes`, which is `toStraightF` at both of its
  ends).

`Opt.NoLti` is the form of `Ska/OptAliasLti.lean`; `Compiler.noLti_of_opt` turns it into the
`finPlain` form of `Compiler/OptLinkBase.lean` that statement (R) reads.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

variable {Map : Type → Type} [HoonMap Map]

/-- A fold over `Option` that stops at `none` keeps an invariant of its steps. -/
theorem foldlBind_inv {α β : Type} {f : β → α → Option β} {I : β → Prop}
    (hf : ∀ a b b', I b → f b a = some b' → I b') :
    ∀ (l : List α) (x : Option β), (∀ b, x = some b → I b) →
      ∀ b', l.foldl (fun acc k => acc.bind fun b => f b k) x = some b' → I b'
  | [], _, hx, b', h => hx b' h
  | a :: l, x, hx, b', h => by
    refine foldlBind_inv hf l _ (fun b hb => ?_) b' h
    cases x with
    | none => cases hb
    | some b0 => exact hf a b0 b (hx b0 rfl) hb

/-- What a bind returns, its second step returns. -/
theorem bind_all {α β : Type} {x : Option α} {f : α → Option β} {Q : β → Prop}
    (h : ∀ a, x = some a → ∀ b, f a = some b → Q b) : ∀ b, x.bind f = some b → Q b := by
  intro b hb
  cases x with
  | none => cases hb
  | some a => exact h a rfl b hb

/-- **`+chase-fin` returns no `%lti`.** -/
theorem chaseFin_noLti {bs : Map Blob} {ren : Nat → Nat} {t t1 : Termin} (h : chaseFin bs ren t = some t1) :
    ∀ n s z o', t1 ≠ Termin.lti n s z o' := by
  intro n s z o' e
  subst e
  cases t with
  | clq s z o | eqq _ s z o | brn s z o | brz s z o =>
    simp only [chaseFin] at h
    cases e1 : chase bs true z <;> cases e2 : chase bs true o <;> rw [e1, e2] at h <;> cases h
  | hop t => simp only [chaseFin] at h; cases e1 : chase bs false t <;> rw [e1] at h <;> cases h
  | bom x =>
    cases x with
    | none => cases h
    | some x => simp only [chaseFin] at h; cases e1 : chase bs true ⟨[], x⟩ <;> rw [e1] at h <;> cases h
  | _ => cases h

section Rewrite
variable (rr : Nat → RM Map Nat) (bs : Map Blob)

/-- **`+rewrite-fin` returns no `%lti`.** -/
theorem rewriteFin_noLti (t : Termin) (st : Nat × Map Nat) :
    ∀ x, rewriteFin rr bs t st = some x → ∀ n s z o', x.1 ≠ Termin.lti n s z o' := by
  have fin : ∀ (y : Option (Termin × (Nat × Map Nat))), (∀ x, y = some x → ∀ n s z o', x.1 ≠ Termin.lti n s z o') →
      ∀ x, y = some x → ∀ n s z o', x.1 ≠ Termin.lti n s z o' := fun _ h => h
  cases t with
  | bom y =>
    cases y <;> simp only [rewriteFin, bindR_apply, pureR_apply] <;> refine fin _ ?_ <;>
      (repeat (refine bind_all fun _ _ => ?_)) <;>
      (intro x hx; cases hx; intro _ _ _ _ e; cases e)
  | lti _ _ _ _ => intro x hx; cases hx
  | _ =>
    simp only [rewriteFin, bindR_apply, pureR_apply]
    refine fin _ ?_
    repeat (refine bind_all fun _ _ => ?_)
    intro x hx; cases hx; intro _ _ _ _ e; cases e

/-- A block of the map path does not end in `%lti`. -/
theorem rewriteBlob_noLti (b : Blob) (st : Nat × Map Nat) :
    ∀ x, rewriteBlob rr bs b st = some x → ∀ n s z o', x.1.fin ≠ Termin.lti n s z o' := by
  show ∀ x, ((rewritePar rr b.par st).bind fun x => (rewriteBody rr b.body x.2).bind fun y =>
    (rewriteFin rr bs b.fin y.2).bind fun z => some ((⟨x.1, y.1, z.1⟩ : Blob), z.2)) = some x →
      ∀ n s z o', x.1.fin ≠ Termin.lti n s z o'
  refine bind_all fun _ _ => bind_all fun y _ => bind_all fun z hz x hx => ?_
  cases hx
  exact rewriteFin_noLti rr bs b.fin y.2 z hz

end Rewrite

variable [HoonMapKeys Map]

theorem noLti_empty : Opt.NoLti (HoonMap.empty : Map Blob) := fun o b hb => by
  rw [HoonMap.get_empty] at hb; cases hb

theorem noLti_put {new : Map Blob} (h : Opt.NoLti new) (k : Nat) {b1 : Blob}
    (hb : ∀ n s z o', b1.fin ≠ Termin.lti n s z o') : Opt.NoLti (HoonMap.put new k b1) := by
  intro o b hg
  rw [HoonMap.get_put] at hg
  split at hg
  · cases hg; exact hb
  · exact h o b hg

/-- The fold of the renaming path. -/
theorem renameBlocks_noLti {bs : Map Blob} {ren : Nat → Nat} {new : Map Blob}
    (h : renameBlocks bs ren = some new) : Opt.NoLti new := by
  unfold renameBlocks at h
  refine foldlBind_inv (I := fun m : Map Blob => Opt.NoLti m) (fun k m m' hm hs => ?_)
    (HoonMapKeys.keys bs) (some HoonMap.empty) (fun b hb => by cases hb; exact noLti_empty) new h
  revert hs
  refine bind_all (Q := fun m' : Map Blob => Opt.NoLti m') (fun b _ m' => ?_) m'
  unfold keepBlock
  split
  · intro hk; cases hk; exact hm
  · intro hk
    cases e : chaseFin bs ren b.fin with
    | none => rw [e] at hk; cases hk
    | some fin => rw [e] at hk; cases hk; exact noLti_put hm k (chaseFin_noLti e)

/-- The fold of the map path. -/
theorem mapBlocks_noLti (rr : Nat → RM Map Nat) {bs : Map Blob} {st0 : Nat × Map Nat} {new : Map Blob}
    (h : mapBlocks rr bs st0 = some new) : Opt.NoLti new := by
  unfold mapBlocks at h
  obtain ⟨⟨new', st'⟩, h2, e2⟩ := Option.map_eq_some_iff.mp h
  cases e2
  refine foldlBind_inv (I := fun p : Map Blob × (Nat × Map Nat) => Opt.NoLti p.1) (fun k p p' hp hs => ?_)
    (HoonMapKeys.keys bs) (some (HoonMap.empty, st0)) (fun b hb => by cases hb; exact noLti_empty) (new', st') h2
  obtain ⟨m, st⟩ := p
  dsimp only at hs
  revert hs
  refine bind_all (Q := fun p' : Map Blob × (Nat × Map Nat) => Opt.NoLti p'.1) (fun b _ p' => ?_) p'
  split
  · intro hk; cases hk; exact hp
  · intro hk
    cases e : rewriteBlob rr bs b st with
    | none => rw [e] at hk; cases hk
    | some x => rw [e] at hk; cases hk; exact noLti_put hp k (rewriteBlob_noLti rr bs b st x e)

/-- **`+to-straight` returns no `%lti` end**, on both of its paths, for any blocks. -/
theorem toStraightF_noLti {cond : Map (Nat × List Nat)} {blocks : Map Blob} {ned : Need} {o : Nat}
    {c : Straight Map} (h : toStraightF cond blocks ned o = some c) : Opt.NoLti c.blocks := by
  unfold toStraightF at h
  simp only at h
  revert h
  refine bind_all (Q := fun c : Straight Map => Opt.NoLti c.blocks) (fun start _ => bind_all fun x _ c => ?_) c
  obtain ⟨input, st⟩ := x
  dsimp only
  split
  · intro h
    obtain ⟨new, h2, e2⟩ := Option.map_eq_some_iff.mp h
    cases e2
    exact renameBlocks_noLti h2
  · intro h
    obtain ⟨new, h2, e2⟩ := Option.map_eq_some_iff.mp h
    cases e2
    exact mapBlocks_noLti _ h2

/-! ## The finish forms -/

variable {S : Type} [HoonSet S]

/-- The whole-subject finish (`+compile-unary`, hints included) makes no `%lti` end. -/
theorem finishLUCH_noLti {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {c : Straight Map}
    (h : finishLUCH (S := S) env snd nm = some c) : Opt.NoLti c.blocks := by
  unfold finishLUCH at h
  revert h
  refine bind_all (Q := fun c : Straight Map => Opt.NoLti c.blocks) (fun p _ c => ?_) c
  obtain ⟨nex, g1⟩ := p
  dsimp only
  refine bind_all (Q := fun c : Straight Map => Opt.NoLti c.blocks) (fun p _ c => ?_) c
  obtain ⟨⟨o, sub⟩, g2⟩ := p
  exact toStraightF_noLti

/-- The n-ary finish with calls makes no `%lti` end. -/
theorem finishLFC_noLti {env : CallEnv} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {c : Straight Map}
    (h : finishLFC (S := S) env nm ord less bake = some c) : Opt.NoLti c.blocks := by
  unfold finishLFC at h
  revert h
  refine bind_all (Q := fun c : Straight Map => Opt.NoLti c.blocks) (fun p _ c => ?_) c
  obtain ⟨nex, g1⟩ := p
  dsimp only
  split
  · intro h; cases h
  refine bind_all (Q := fun c : Straight Map => Opt.NoLti c.blocks) (fun p _ c => ?_) c
  obtain ⟨nedFinal, g2⟩ := p
  dsimp only
  refine bind_all (Q := fun c : Straight Map => Opt.NoLti c.blocks) (fun p _ c => ?_) c
  obtain ⟨u, g3⟩ := p
  dsimp only
  refine bind_all (Q := fun c : Straight Map => Opt.NoLti c.blocks) (fun p _ c => ?_) c
  obtain ⟨u', g4⟩ := p
  exact toStraightF_noLti

/-- The end of `finish` at `pessimized` makes no `%lti` end. -/
theorem finPes_noLti {ring : Bell → Option Noun} {pes : Option (Bell × NeedOrd)} {ned : Need} {o : Nat}
    {g : Gen Map} {c : Straight Map} (h : finPes ring pes ned o g = some c) : Opt.NoLti c.blocks := by
  unfold finPes at h
  split at h
  · exact toStraightF_noLti h
  · revert h
    refine bind_all (Q := fun c : Straight Map => Opt.NoLti c.blocks) (fun p _ c => ?_) c
    obtain ⟨⟨nd, first⟩, g'⟩ := p
    exact toStraightF_noLti

/-- The soft finish (pessimized or not) makes no `%lti` end. -/
theorem finishLFCS2_noLti {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)} {c : Straight Map}
    (h : finishLFCS2 (S := S) env snd tapS nm ord less bake pes = some c) : Opt.NoLti c.blocks := by
  unfold finishLFCS2 at h
  revert h
  refine bind_all (Q := fun c : Straight Map => Opt.NoLti c.blocks) (fun p _ c => ?_) c
  obtain ⟨nex, g1⟩ := p
  dsimp only
  split
  · intro h; cases h
  refine bind_all (Q := fun c : Straight Map => Opt.NoLti c.blocks) (fun p _ c => ?_) c
  obtain ⟨nedFinal, g2⟩ := p
  dsimp only
  refine bind_all (Q := fun c : Straight Map => Opt.NoLti c.blocks) (fun p _ c => ?_) c
  obtain ⟨u, g3⟩ := p
  dsimp only
  refine bind_all (Q := fun c : Straight Map => Opt.NoLti c.blocks) (fun g3' _ c => ?_) c
  refine bind_all (Q := fun c : Straight Map => Opt.NoLti c.blocks) (fun p _ c => ?_) c
  obtain ⟨u', g4⟩ := p
  exact finPes_noLti

end Comp
end SkaModel
end Formalization

#check @Formalization.SkaModel.Comp.foldlBind_inv
#check @Formalization.SkaModel.Comp.bind_all
#check @Formalization.SkaModel.Comp.chaseFin_noLti
#check @Formalization.SkaModel.Comp.rewriteFin_noLti
#check @Formalization.SkaModel.Comp.renameBlocks_noLti
#check @Formalization.SkaModel.Comp.mapBlocks_noLti
#check @Formalization.SkaModel.Comp.toStraightF_noLti
#check @Formalization.SkaModel.Comp.finishLUCH_noLti
#check @Formalization.SkaModel.Comp.finishLFC_noLti
#check @Formalization.SkaModel.Comp.finPes_noLti
#check @Formalization.SkaModel.Comp.finishLFCS2_noLti
#print axioms Formalization.SkaModel.Comp.toStraightF_noLti
#print axioms Formalization.SkaModel.Comp.finishLFCS2_noLti
