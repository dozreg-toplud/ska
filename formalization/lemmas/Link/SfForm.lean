import lemmas.Link.L2Base
import lemmas.Link.Mold.Soft

/-!
# The door form on `GenSf` (track PIL, run nine): the Lean side

An arm of `+comp` that reads or writes `soft.gen` / `sofp.gen` has its model in `CMS` (state `GenSf`: `Gen` with the
two soft tables).  The link scripts state it as an arm of the door (key `sf` of its entry, or a model whose type
names `CMS`): the state noun is `genSfNoun g cache sofs` (lemmas/Link/Mold/Soft.lean), the frame's two other nouns
any nouns.  The proof opens the state (`⟨⟨fields⟩, soft, sofp⟩`) and `genSfNoun`, so a callee in `CM` (`liftS m`)
is used by its own theorem at the frame `[cache soft sofp sofs]`.

Here: the mode of `gen` through a model in `CMS` (`KeepsDropS`, the twin of `KeepsDrop` of MoldsGen.lean, and
`l2_dropsS`, which states the fact for every model hypothesis in the context).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

variable {Map : Type → Type}

/-- The model does not change the mode of `gen`. -/
class KeepsDropS {α : Type} (m : CMS Map α) : Prop where
  keeps : ∀ (s : GenSf Map) (r : α × GenSf Map), m s = some r → r.2.g.drop = s.g.drop

theorem drop_ofS {α : Type} {m : CMS Map α} [KeepsDropS m] {s : GenSf Map} {r : α × GenSf Map} (h : m s = some r) :
    r.2.g.drop = s.g.drop := KeepsDropS.keeps s r h

instance keepsDropS_pure {α : Type} (a : α) : KeepsDropS (pure a : CMS Map α) :=
  ⟨fun s r h => by simp only [pure, StateT.pure, Option.some.injEq] at h; subst h; rfl⟩

theorem keepsDropS_bind' {α β : Type} {m : CMS Map α} {f : α → CMS Map β} (hm : KeepsDropS m)
    (hf : ∀ a, KeepsDropS (f a)) : KeepsDropS (m >>= f) :=
  ⟨fun s r h => by
    simp only [bind, StateT.bind, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨a, s1, h1, h2⟩ := h
    exact ((hf a).keeps s1 r h2).trans (hm.keeps s (a, s1) h1)⟩

instance keepsDropS_bind {α β : Type} (m : CMS Map α) (f : α → CMS Map β) [hm : KeepsDropS m]
    [hf : ∀ a, KeepsDropS (f a)] : KeepsDropS (m >>= f) := keepsDropS_bind' hm hf

/-- A model of `CM` under `liftS` keeps the mode when it does in `CM`. -/
instance keepsDropS_liftS {α : Type} (m : CM Map α) [hm : KeepsDrop m] : KeepsDropS (liftS m) :=
  ⟨fun s r h => by
    simp only [liftS, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨a, g1, h1, rfl⟩ := h
    exact hm.keeps s.g (a, g1) h1⟩

instance keepsDropS_softEnd [HoonMap Map] (l : Nat) : KeepsDropS (softEnd l : CMS Map Unit) :=
  ⟨fun s r h => by simp only [softEnd, Option.some.injEq] at h; subst h; rfl⟩

instance keepsDropS_map {α β : Type} (f : α → β) (m : CMS Map α) [hm : KeepsDropS m] : KeepsDropS (f <$> m) :=
  ⟨fun s r h => by
    simp only [Functor.map, StateT.map, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.exists] at h
    obtain ⟨a, s1, h1, rfl⟩ := h
    exact hm.keeps s (a, s1) h1⟩

/-- A step that leaves the `Gen` part as it is (a read or a write of the soft tables) keeps the mode. -/
theorem keepsDropS_of_g {α : Type} {m : CMS Map α} (h : ∀ s r, m s = some r → r.2.g = s.g) : KeepsDropS m :=
  ⟨fun s r hr => by rw [h s r hr]⟩

/-! ### The primitives of `CMS` (run ten: what the callees of the trap of `+run` are written with) -/

instance keepsDrop_liftO {α : Type} (x : Option α) : KeepsDrop (liftO x : CM Map α) :=
  ⟨fun g r h => by simp only [liftO, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl⟩

instance keepsDropS_crashS {α : Type} : KeepsDropS (crashS : CMS Map α) :=
  ⟨fun s r h => by simp only [crashS, reduceCtorEq] at h⟩

instance keepsDropS_withSoft {α : Type} [HoonMap Map] (k : (Nat → Bool) → CMS Map α) [hk : ∀ f, KeepsDropS (k f)] :
    KeepsDropS (withSoft k) :=
  ⟨fun s r h => (hk s.isSoft).keeps s r h⟩

instance keepsDropS_sofpGet [HoonMap Map] (l : Nat) : KeepsDropS (sofpGet l : CMS Map (Option SoftPart)) :=
  ⟨fun s r h => by simp only [sofpGet, Option.some.injEq] at h; subst h; rfl⟩

instance keepsDropS_softHead [HoonMap Map] (o : Nat) : KeepsDropS (softHead o : CMS Map Nat) :=
  ⟨fun s r h => by simp only [softHead, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl⟩

instance keepsDropS_softName [HoonMap Map] (p : SoftPart) : KeepsDropS (softName p : CMS Map Nat) :=
  keepsDropS_bind' inferInstance (fun _ => ⟨fun s r h => by simp only [Option.some.injEq] at h; subst h; rfl⟩)

instance keepsDropS_softNew [HoonMap Map] (o kin : Nat) (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd)
    (pro out : Nat) (aux : Option (Nat × Noun)) (key : Option Noun) :
    KeepsDropS (softNew o kin b rin ned sur pro out aux key : CMS Map Unit) :=
  ⟨fun s r h => by simp only [softNew, Option.some.injEq] at h; subst h; rfl⟩

instance keepsDropS_softAsk [HoonMap Map] (l src : Nat) (ned : Need) (x : Nat) :
    KeepsDropS (softAsk l src ned x : CMS Map Unit) :=
  ⟨fun s r h => by
    unfold softAsk at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, rfl⟩ := h
      rfl⟩

instance keepsDropS_softMake {S : Type} [HoonSet S] [HoonMap Map] (p : SoftPart) (x s : Nat) (way : LazyWay)
    (sur : Sure S) : KeepsDropS (softMake p x s way sur : CMS Map (List (LazyEnt S))) := by
  unfold softMake
  split
  · infer_instance
  · split
    · infer_instance
    · exact keepsDropS_bind' inferInstance (fun _ => inferInstance)

/-- An entry of `soft.gen` that the Nock rebuilt field by field (`s(head h, last l)` of `+soft-bond`), read as
the encoder's (the twin of `softCall_fold` of lemmas/Link/Mold/Soft.lean with any `req`). -/
theorem softCall_fold_any (k : Nat) (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd)
    (p h l pro out : Nat) (aux : Option (Nat × Noun)) (key : Option Noun) (req : List (Nat × Need × Nat × Nat)) :
    C (kinNoun k) (C b.toNoun (C (unitNoun id rin) (C (needNoun ned) (C sur.toNoun
      (C (A p) (C (A h) (C (A l) (C (A pro) (C (A out)
        (C (auxNoun aux) (C (unitNoun id key) (listNoun reqNoun req))))))))))))
      = softCallNoun ⟨k, b, rin, ned, sur, p, h, l, pro, out, aux, key, req⟩ := rfl

/-- `KeepsDropS` of a model written with `do`, `match` and the arms before it (the twin of `keeps_drop`). -/
syntax "keeps_dropS" : tactic
macro_rules
  | `(tactic| keeps_dropS) => `(tactic| first
      | infer_instance
      | assumption
      | (intro _; keeps_dropS)
      | (apply keepsDropS_bind' <;> keeps_dropS)
      | (split <;> keeps_dropS)
      | (refine ⟨fun _ _ h => ?_⟩; simp at h; (try subst h); (try rfl); done)
      -- a read of a soft table that may fail, then a write of one (`(get ..).map fun c => ((), { s with soft := .. })`)
      | (refine ⟨fun _ _ h => ?_⟩; simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at h;
         (repeat (obtain ⟨_, h⟩ := h)); (try subst h); rfl))

open Lean Elab Tactic Meta in
/-- For every hypothesis `h : m s = some r` of a model in `CMS` that keeps the mode: the fact
`r.2.g.drop = s.g.drop`, brought to `w.g.drop = false` by the facts before it. -/
elab "l2_dropsS" : tactic => withMainContext do
  let lctx ← getLCtx
  let mut n := 0
  for d in lctx do
    if d.isImplementationDetail then continue
    let pf? ← try
        let pf ← mkAppM ``Formalization.Link.drop_ofS #[d.toExpr]
        pure (some pf)
      catch _ => pure none
    if let some pf := pf? then
      let ty ← inferType pf
      let goal ← getMainGoal
      let goal ← goal.assert `hdrop ty pf
      let (_, goal) ← goal.intro1P
      replaceMainGoal [goal]
      let id := mkIdent `hdrop
      evalTactic (← `(tactic| ((try dsimp only at $id:ident) <;> (try simp only [*] at $id:ident))))
      n := n + 1
  if n == 0 then throwError "l2_dropsS: no hypothesis of a model in CMS that keeps the mode"

#print axioms keepsDropS_bind'
#print axioms keepsDropS_softMake
#print axioms keepsDropS_softAsk
#print axioms softCall_fold_any
#print axioms keepsDropS_liftS

end Link
end Formalization
