import proofs.Link.Support.Molds
import proofs.Sound.Interpreter.Types
import proofs.Model.Ska.CompModel
import proofs.Link.Hoon.TreapMap

/-!
# The encoder of the state of `+comp`

`+comp` is a door `|_  gen=line-short` (Hoon line 3267):

    [re-gen bo-gen id-gen mode blocks tags cond cache soft sofp sofs mine]

The model's `Gen` (`proofs/Model/Ska/CompModel.lean`) keeps the first seven fields (`mode` as the flag `drop`).
`genNoun g fr` is the Hoon's noun with the rest, `[cache soft sofp sofs mine]`, carried as ONE noun `fr`, the frame:
an arm that neither reads nor writes those five is linked for every `fr`.  (The cache is in the frame
because the model takes `CallEnv.need` pure, while the Hoon threads the cache through `gen`.)

A second fact keeps `genNoun` and `Blob.toNoun` FOLDED: `slot?` reads through them (the simproc `slotLit` unfolds
a definition on its way), and what an edit (`gen(blocks ..)`, `blob(body ..)`) leaves, a tuple written out, is
folded back by `genNoun_fold` and `blob_fold`, so that the fact of a callee, stated on `genNoun g fr`, matches.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- `?(%drop %run)`. -/
def modeNoun (drop : Bool) : Noun := if drop then A 0x706f7264 else A 0x6e7572

/-- A value of `cond`: `[def=@uvre tag=(list @uxid)]`. -/
def condNoun (p : Nat × List Nat) : Noun := C (A p.1) (listNoun A p.2)

variable {Map : Type → Type} [HoonMap Map]

/-- **The noun of `gen`**, with the frame `fr = [cache soft sofp sofs mine]`. -/
def genNoun (g : Gen Map) (fr : Noun) : Noun :=
  C (A g.re) (C (A g.bo) (C (A g.id) (C (modeNoun g.drop)
    (C (HoonMap.toNoun Blob.toNoun g.blocks) (C (HoonMap.toNoun (listNoun A) g.tags)
      (C (HoonMap.toNoun condNoun g.cond) fr))))))

/-- A tuple that an edit of `gen` leaves is the noun of a state. -/
theorem genNoun_fold (re bo id : Nat) (d : Bool) (bl : Map Blob) (tg : Map (List Nat))
    (cd : Map (Nat × List Nat)) (fr : Noun) :
    C (A re) (C (A bo) (C (A id) (C (modeNoun d)
      (C (HoonMap.toNoun Blob.toNoun bl) (C (HoonMap.toNoun (listNoun A) tg)
        (C (HoonMap.toNoun condNoun cd) fr)))))) = genNoun ⟨re, bo, id, d, bl, tg, cd⟩ fr := rfl

/-- A tuple that an edit of a block leaves is the noun of a block. -/
theorem blob_fold (p : List Nat) (l : List Pole) (f : Termin) :
    C (listNoun A p) (C (listNoun Pole.toNoun l) f.toNoun) = Blob.toNoun ⟨p, l, f⟩ := rfl

/-- `+$  need` (Hoon line 3116). -/
def needNoun : Need → Noun
  | Need.pair p q => C (needNoun p) (needNoun q)
  | Need.both r h t => C (A Tag.both) (C (A r) (C (needNoun h) (needNoun t)))
  | Need.this r => C (A Tag.this) (A r)
  | Need.none => C (A Tag.none) (A 0)
  | Need.lax g r h t => C (A Tag.lax) (C (A g) (C (A r) (C (needNoun h) (needNoun t))))

/-- Every `need` is a cell: a test `?=(^ -.ned)` on a pair does not open its head. -/
theorem needNoun_wut (n : Need) : wut (needNoun n) = A 0 := by
  cases n <;> simp [needNoun, nock_exec]

theorem needNoun_ne_atom (n : Need) (a : Nat) : needNoun n ≠ A a := by
  cases n <;> simp [needNoun]

theorem atom_ne_needNoun (n : Need) (a : Nat) : A a ≠ needNoun n := fun h => needNoun_ne_atom n a h.symm

/-- What the inlined `+lax-parts` leaves is the list of the model (the tags as `simp` leaves them): a caller
that hands it to `+weld` meets it as `listNoun`. -/
theorem laxParts_fold (g r : Nat) :
    C (C (A 7171433) (C (A 1) (A g))) (C (C (A 7171433) (C (A 0) (A r))) (A 0))
      = listNoun Pole.toNoun (laxPartsOps g r) := rfl

/-- The encoder of a unit at its two constructors (the definition, named in a simp set, would open at a variable
too, and `link_peek` would no longer see the encoded value). -/
theorem unitNoun_link_none {α : Type} (f : α → Noun) : unitNoun f Option.none = A 0 := rfl
theorem unitNoun_link_some {α : Type} (f : α → Noun) (x : α) : unitNoun f (some x) = C (A 0) (f x) := rfl

/-- The value of `cond` as `+proxy` builds it, read as the encoder's (so that the link of `put:by` sees `f v`). -/
theorem link_cond_fold (a : Nat) (l : List Nat) : C (A a) (listNoun A l) = condNoun (a, l) := rfl

theorem link_flag_true : flag true = A 0 := rfl
theorem link_flag_false : flag false = A 1 := rfl

/-- `prove_fits` at a known atom that is the mode of a `gen` (a state in a sample: the `gen-init` of a roll's
gate): by the hypothesis on its `drop`.  This rule is tried before the steps of `prove_fits` in `SecondFactBase.lean` (a later
rule for the same tactic comes first), so it starts with a test that costs nothing where it does not apply. -/
macro_rules
  | `(tactic| prove_fits) => `(tactic|
      (link_goal_fits_atom; refine (show fits _ (Knowledge.atom _) _ from ?_); simp [fits, modeNoun, *]; done))

/-! ## The mode of `gen` through a model of the door

An arm of the door that calls two arms in a row hands the second the `gen` that the first returned: a variable,
of which the caller's script knows only what the first callee's model says.  The callee's bell knows the mode
(`%run`), so the script needs `drop = false` of that `gen`: `KeepsDrop` (an instance per model, found by
instance search) and `link_drops` (the fact, for every model hypothesis in the context). -/

/-- The model does not change the mode of `gen`. -/
class KeepsDrop {α : Type} (m : CM Map α) : Prop where
  keeps : ∀ (g : Gen Map) (r : α × Gen Map), m g = some r → r.2.drop = g.drop

theorem drop_of {α : Type} {m : CM Map α} [KeepsDrop m] {g : Gen Map} {r : α × Gen Map} (h : m g = some r) :
    r.2.drop = g.drop := KeepsDrop.keeps g r h

instance keepsDrop_pure {α : Type} (a : α) : KeepsDrop (pure a : CM Map α) :=
  ⟨fun g r h => by simp only [pure, StateT.pure, Option.some.injEq] at h; subst h; rfl⟩

instance keepsDrop_bind {α β : Type} (m : CM Map α) (f : α → CM Map β) [hm : KeepsDrop m]
    [hf : ∀ a, KeepsDrop (f a)] : KeepsDrop (m >>= f) :=
  ⟨fun g r h => by
    simp only [bind, StateT.bind, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨a, g1, h1, h2⟩ := h
    exact ((hf a).keeps g1 r h2).trans (hm.keeps g (a, g1) h1)⟩

instance keepsDrop_map {α β : Type} (f : α → β) (m : CM Map α) [hm : KeepsDrop m] : KeepsDrop (f <$> m) :=
  ⟨fun g r h => by
    simp only [Functor.map, StateT.map, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.exists] at h
    obtain ⟨a, g1, h1, rfl⟩ := h
    exact hm.keeps g (a, g1) h1⟩

instance keepsDrop_re : KeepsDrop (re : CM Map Nat) :=
  ⟨fun g r h => by simp only [re, Option.some.injEq] at h; subst h; rfl⟩

instance keepsDrop_oo : KeepsDrop (oo : CM Map Nat) :=
  ⟨fun g r h => by simp only [oo, Option.some.injEq] at h; subst h; rfl⟩

instance keepsDrop_addOps (o : Nat) (ops : List Pole) : KeepsDrop (addOps o ops : CM Map Unit) :=
  ⟨fun g r h => by
    unfold addOps at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨b, _, rfl⟩ := h
      rfl⟩

/-- `keepsDrop_bind` with its premises as goals: for a `do` whose continuation is a `match` on what the first
step returned (`let (a, b) ← m`), which instance search does not open. -/
theorem keepsDrop_bind' {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : KeepsDrop m)
    (hf : ∀ a, KeepsDrop (f a)) : KeepsDrop (m >>= f) :=
  keepsDrop_bind (hm := hm) (hf := hf) m f

/-- `KeepsDrop` of a model written with `do`, `match` and the arms before it.  In a recursive model
(`fun_induction model args <;> keeps_drop`) the induction hypotheses are taken as they are. -/
syntax "keeps_drop" : tactic
macro_rules
  | `(tactic| keeps_drop) => `(tactic| first
      | infer_instance
      | assumption
      | (intro _; keeps_drop)
      | (apply keepsDrop_bind' <;> keeps_drop)
      | (split <;> keeps_drop)
      | (refine ⟨fun _ _ h => ?_⟩; simp at h; done))

open Lean Elab Tactic Meta in
/-- For every hypothesis `h : m g = some r` of a model that keeps the mode: the fact `r.2.drop = g.drop`, brought
to `w.drop = false` by the facts before it (the hypotheses are in the order of the calls). -/
elab "link_drops" : tactic => withMainContext do
  let lctx ← getLCtx
  let mut n := 0
  for d in lctx do
    if d.isImplementationDetail then continue
    let pf? ← try
        let pf ← mkAppM ``Formalization.Link.drop_of #[d.toExpr]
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
  if n == 0 then throwError "link_drops: no hypothesis of a model that keeps the mode"

/-! ## The context of a callee in the door

An arm of the door calls another with a `gen` that it changed.  The callee's context fact is about the new core
`[bat gen' pay]`: the battery and the payload are the caller's (`Knowledge.le` on the two knowledges, one kernel
evaluation each), and the new `gen` fits what the callee's bell knows of it (`prove_fits_gen`: the mode). -/

theorem fits_door {st : Store} (hS : st.OK) {kC kE : Knowledge} {bat gN gN' pay : Noun}
    (h : fits st kC (C bat (C gN pay)))
    (e : kE = Knowledge.cell (Knowledge.slotP st [false] kE) (Knowledge.cell (Knowledge.slotP st [true, false] kE) (Knowledge.slotP st [true, true] kE)))
    (hb : Knowledge.le st (Knowledge.slotP st [false] kC) (Knowledge.slotP st [false] kE) = true)
    (hp : Knowledge.le st (Knowledge.slotP st [true, true] kC) (Knowledge.slotP st [true, true] kE) = true)
    (hg : fits st (Knowledge.slotP st [true, false] kE) gN') : fits st kE (C bat (C gN' pay)) := by
  have e1 : slotAtPath (C bat (C gN pay)) [false] = some bat := by simp [slotAtPath]
  have e2 : slotAtPath (C bat (C gN pay)) [true, true] = some pay := by simp [slotAtPath]
  rw [e]
  exact ⟨_, _, rfl, le_sound hS _ _ _ hb (slotP_sound hS [false] kC _ _ h e1),
    _, _, rfl, hg, le_sound hS _ _ _ hp (slotP_sound hS [true, true] kC _ _ h e2)⟩

/-- What a bell knows of a part of its subject, handed to a callee that knows no more of that part. -/
theorem fits_from {st : Store} (hS : st.OK) {kC k : Knowledge} {x y : Noun} (p : List Bool) (h : fits st kC x)
    (hy : slotAtPath x p = some y) (hle : Knowledge.le st (Knowledge.slotP st p kC) k = true) : fits st k y :=
  le_sound hS _ _ _ hle (slotP_sound hS p kC _ _ h hy)

/-- The new `gen` fits what the callee knows of it: field by field; the frame (`cache soft sofp sofs`, one noun
that no arm of this kind writes) by what the caller's bell knows of it. -/
syntax "prove_fits_gen" : tactic
macro_rules
  | `(tactic| prove_fits_gen) => `(tactic| first
      | exact trivial
      | (apply fits_cellI <;> prove_fits_gen)
      | (refine fits_from (mkStore_ok _) [true, false, true, true, true, true, true, true, true]
          ‹fits _ _ (C _ (C _ _))› ?_ ?_; (focus (simp [slotAtPath, genNoun]; done)); kernel_rfl)
      -- the frame with a NEW cache (the final-cache form): the rest `[soft sofp sofs]` by what the caller's bell
      -- knows of it; of the cache no bell of the four arms knows anything (`exact trivial` above)
      | (refine fits_from (mkStore_ok _) [true, false, true, true, true, true, true, true, true, true]
          ‹fits _ _ (C _ (C _ _))› ?_ ?_; (focus (simp [slotAtPath, genNoun]; done)); kernel_rfl)
      -- the mode, by the hypothesis on `drop`.  Not on a cell: there the parts were tried above, and this step at
      -- a cell whose part failed proves nothing more (0.1 s a try on every cell around the mode of a state whose
      -- `drop` is not known yet: 2.5 s of a case of the trap of `+run`)
      | ((fail_if_success (apply fits_cellI)); simp [fits, modeNoun, *]; done))

syntax "prove_fits_door" : tactic
macro_rules
  | `(tactic| prove_fits_door) => `(tactic| first
      | (refine fits_door (mkStore_ok _) ‹fits _ _ (C _ (C _ _))› ?_ ?_ ?_ ?_ <;> (first | kernel_rfl | prove_fits_gen))
      | prove_fits
      | fail "prove_fits_door: the context is not the door's core with what the bell knows")

/-- `prove_fits_door` with every comparison checked where it stands (it fails when the callee's context is not the door's
core): for a use that is a test, as `prove_fits!`. -/
syntax "prove_fits_door!" : tactic
macro_rules
  | `(tactic| prove_fits_door!) => `(tactic| first
      | (refine fits_door (mkStore_ok _) ‹fits _ _ (C _ (C _ _))› ?_ ?_ ?_ ?_ <;> (first | link_kernel_rfl | prove_fits_gen))
      | prove_fits!
      | fail "prove_fits_door!: the context is not the door's core with what the bell knows")

end Link
end Formalization
