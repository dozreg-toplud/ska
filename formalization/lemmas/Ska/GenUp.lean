import lemmas.Ska.Trip
import lemmas.Ska.ArmWalk

/-!
# The one order on states (track M41)

`GUp g g'`: what no step of `+comp` lowers.  The census of the state writers (track M41,
`scratch-2026-12-09b/track-m41/writers.md`) finds, over the primitive steps of the model (the
definitions `fun g => ..` of `CM`), that `re` and `id` only go up (`+re`, `+proxy`, `sectStep`;
`+id`), `bo` only goes up (`+oo`), no step writes `drop`, and `blocks`, `tags` and `cond` are only
ever `put` (`+emir`, `+add-ops`, `+insert-hop`, `jabBlock`; `+set-tag`, `+copy-tag`; `+proxy`,
`sectStep`), so a key of each stays a key.  These seven clauses are `GUp`, a preorder.

`UpM m`: every run of `m` goes up, the relation instance of `Raw.Trip` at `GUp` (`Trip.lean`), so
its combinator laws are `Trip`'s.  Proved once per primitive (`UpM.re'` .. `UpM.sectStep'`), then
the walk bundles of `ArmWalkNeed.lean`, `ArmWalk.lean` and `ForkWalk.lean` (`up_quietSteps`,
`up_needSteps`, `up_forkSteps`, `up_sectSteps`, and `get`, `+proxy`, `+emit` for `GetDropLaw`, `ProxyLaw`,
`EmitLaw`) give the walked helpers in one line each, and `+forl` is read off its spec (`up_forl`, `forl_eq`).

The users of the order read its fields (`UpM.up`, and `UpM.off` for a state that does not drop).
Track M46 deleted the calculi that were clauses of it, `KM` (`re`, `bo`, `drop`, the keys of `tags`),
`BoUp` (`bo`, `re`, `drop`) and `BoM` (`bo`): their helpers are `up_*` here, in
`Compiler/CompRunKeep.lean`, `Compiler/CompForkKeep.lean` and `RawStSoftEmit.lean`.  Track M50 deleted
`KD` (`drop`) and its file `CompDropKeep.lean`: its users read `(.up ..).drop`, and its arms of the
fork-free model (`run` and the arms it calls, `up_run`) are here.  The keeps (`KT`, `KC`, `QM`, `FB`, `CFM`, ...) are not clauses:
each fails at a primitive that writes what it keeps.  `+sect` and `+fork`
are walked: their specs (`sect_spec`, `forkL_spec`) hold only off `drop` or give the counters alone.
`+soft-bond` (on `CMS`) is in `GenUpSoft.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## The order -/

/-- **A key of `m` stays a key in `m'`.** -/
def KeysUp {ν : Type} (m m' : Map ν) : Prop :=
  ∀ o, (HoonMap.get m o).isSome = true → (HoonMap.get m' o).isSome = true

theorem KeysUp.refl {ν : Type} (m : Map ν) : KeysUp m m := fun _ h => h

theorem KeysUp.trans {ν : Type} {a b c : Map ν} (h1 : KeysUp a b) (h2 : KeysUp b c) : KeysUp a c :=
  fun o h => h2 o (h1 o h)

theorem KeysUp.put {ν : Type} (m : Map ν) (k : Nat) (v : ν) : KeysUp m (HoonMap.put m k v) := fun o h => by
  rw [HoonMap.get_put]
  split
  · rfl
  · exact h

theorem KeysUp.foldl_put {ν : Type} (v : ν) :
    ∀ (ks : List Nat) (m : Map ν), KeysUp m (ks.foldl (fun m o => HoonMap.put m o v) m)
  | [], m => KeysUp.refl m
  | k :: ks, m => (KeysUp.put m k v).trans (KeysUp.foldl_put v ks _)

/-- **The order on states**: the counters go up, `drop` stays, and a key of `blocks`, `tags` or
`cond` stays a key. -/
structure GUp (g g' : Gen Map) : Prop where
  re : g.re ≤ g'.re
  bo : g.bo ≤ g'.bo
  id : g.id ≤ g'.id
  drop : g'.drop = g.drop
  blocks : KeysUp g.blocks g'.blocks
  tags : KeysUp g.tags g'.tags
  cond : KeysUp g.cond g'.cond

theorem GUp.refl (g : Gen Map) : GUp g g :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, KeysUp.refl _, KeysUp.refl _, KeysUp.refl _⟩

theorem GUp.trans {g0 g1 g2 : Gen Map} (a : GUp g0 g1) (b : GUp g1 g2) : GUp g0 g2 :=
  ⟨Nat.le_trans a.re b.re, Nat.le_trans a.bo b.bo, Nat.le_trans a.id b.id, b.drop.trans a.drop,
    a.blocks.trans b.blocks, a.tags.trans b.tags, a.cond.trans b.cond⟩

/-- A step that only writes `blocks`, by keeping its keys. -/
theorem GUp.ofBlocks (g : Gen Map) {bl : Map Blob} (h : KeysUp g.blocks bl) : GUp g { g with blocks := bl } :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, h, KeysUp.refl _, KeysUp.refl _⟩

/-! ## The calculus: `Trip` at `GUp` -/

/-- **Every run of `m` goes up the order**: the relation instance of `Raw.Trip` at `GUp`. -/
abbrev UpM {α : Type} (m : CM Map α) : Prop :=
  Raw.Trip id (fun _ => True) (fun g g' : Gen Map => GUp g g') (fun _ => True) m (fun _ _ => True)

namespace UpM

theorem up {α : Type} {m : CM Map α} (h : UpM m) : ∀ g x g', m g = some (x, g') → GUp g g' := Raw.Trip.rel h

theorem pure' {α : Type} (a : α) : UpM (pure a : CM Map α) := Raw.Trip.pure' GUp.refl fun _ _ => trivial

theorem bind' {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : UpM m) (hf : ∀ a, UpM (f a)) :
    UpM (m >>= f) := Raw.Trip.bind' (fun _ _ _ a b => a.trans b) hm hf

theorem fail {α : Type} : UpM (fun _ => Option.none : CM Map α) := Raw.Trip.fail

theorem crash {α : Type} : UpM (crashM : CM Map α) := fail

theorem ite' {α : Type} (c : Prop) [Decidable c] {a b : CM Map α} (ha : UpM a) (hb : UpM b) :
    UpM (if c then a else b) := Raw.Trip.ite' c ha hb

/-! ### The primitives, once -/

theorem get' : UpM (get : CM Map (Gen Map)) := Raw.Trip.ofSame GUp.refl fun g x g' h => by cases h; rfl

theorem getCond' : UpM (getCond : CM Map (Map (Nat × List Nat))) := Raw.Trip.ofSame GUp.refl fun g x g' h => by cases h; rfl

theorem liftO' {α : Type} (x : Option α) : UpM (liftO x : CM Map α) :=
  Raw.Trip.ofSame GUp.refl fun g a g' h => by obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp h; cases e; rfl

theorem re' : UpM (re : CM Map Nat) := Raw.Trip.ofRel fun g x g' h => by
  cases h; exact ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl, KeysUp.refl _, KeysUp.refl _, KeysUp.refl _⟩

theorem oo' : UpM (oo : CM Map Nat) := Raw.Trip.ofRel fun g x g' h => by
  cases h; exact ⟨Nat.le_refl _, Nat.le_succ _, Nat.le_refl _, rfl, KeysUp.refl _, KeysUp.refl _, KeysUp.refl _⟩

theorem freshId' : UpM (freshId : CM Map Nat) := Raw.Trip.ofRel fun g x g' h => by
  cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_succ _, rfl, KeysUp.refl _, KeysUp.refl _, KeysUp.refl _⟩

theorem idM' : UpM (idM : CM Map Nat) := Raw.Trip.ofRel fun g x g' h => by
  cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_succ _, rfl, KeysUp.refl _, KeysUp.refl _, KeysUp.refl _⟩

theorem setTag' (o : Nat) (region : List Nat) : UpM (setTag o region : CM Map Unit) :=
  Raw.Trip.ofRel fun g x g' h => by
    cases h
    split
    · exact GUp.refl g
    · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, KeysUp.refl _, KeysUp.put _ _ _, KeysUp.refl _⟩

theorem emir' (o : Nat) (b : Blob) : UpM (emir o b : CM Map Unit) :=
  Raw.Trip.ofRel fun g x g' h => by
    cases h
    split
    · exact GUp.refl g
    · exact GUp.ofBlocks g (KeysUp.put _ _ _)

theorem emit' (b : Blob) : UpM (emit b : CM Map Nat) :=
  Raw.Trip.ofRel fun g x g' h => by
    rw [emit_apply] at h
    cases h
    refine ⟨Nat.le_refl _, Nat.le_succ _, Nat.le_refl _, rfl, ?_, KeysUp.refl _, KeysUp.refl _⟩
    show KeysUp g.blocks (if g.drop then g.blocks else HoonMap.put g.blocks g.bo b)
    split
    · exact KeysUp.refl _
    · exact KeysUp.put _ _ _

theorem addOps' (o : Nat) (ops : List Pole) : UpM (addOps o ops : CM Map Unit) :=
  Raw.Trip.ofRel fun g x g' h => by
    unfold addOps at h
    split at h
    · cases h; exact GUp.refl g
    · obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp h; cases e; exact GUp.ofBlocks g (KeysUp.put _ _ _)

theorem proxy' (r o : Nat) : UpM (proxy r o : CM Map Nat) :=
  Raw.Trip.ofRel fun g x g' h => by
    unfold proxy at h
    simp only at h
    split at h
    · cases h; exact ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl, KeysUp.refl _, KeysUp.refl _, KeysUp.refl _⟩
    · obtain ⟨tag, _, e⟩ := Option.map_eq_some_iff.mp h
      cases e; exact ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl, KeysUp.refl _, KeysUp.refl _, KeysUp.put _ _ _⟩

theorem copyTag' (frm : Nat) (tos : List Nat) : UpM (copyTag frm tos : CM Map Unit) :=
  Raw.Trip.ofRel fun g x g' h => by
    unfold copyTag at h
    split at h
    · cases h; exact GUp.refl g
    · obtain ⟨rg, _, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, KeysUp.refl _, KeysUp.foldl_put _ tos _, KeysUp.refl _⟩

theorem insertHop' (a o1 o2 : Nat) : UpM (insertHop a o1 o2 : CM Map Unit) :=
  Raw.Trip.ofRel fun g x g' h => by
    unfold insertHop at h
    split at h
    · cases h; exact GUp.refl g
    · obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · split at h
        · cases h
        · cases h; exact GUp.ofBlocks g ((KeysUp.put _ _ _).trans (KeysUp.put _ _ _))
      · cases h

theorem jabBlock' (o : Nat) (f : Blob → Option Blob) : UpM (jabBlock o f : CM Map Unit) :=
  Raw.Trip.ofRel fun g x g' h => by
    unfold jabBlock at h
    obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', -, e⟩ := Option.map_eq_some_iff.mp h
    cases e; exact GUp.ofBlocks g (KeysUp.put _ _ _)

theorem sectStep' (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) (acc : SectAcc Map) (k : Nat) :
    UpM (sectStep rid yes made acc k) :=
  Raw.Trip.ofRel fun g y g' h => by
    unfold sectStep at h
    split at h
    · cases h; exact GUp.refl g
    · split at h
      · cases h; exact GUp.refl g
      · split at h
        · cases h
          exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, KeysUp.refl _, KeysUp.refl _, KeysUp.put _ _ _⟩
        · cases h
          exact ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl, KeysUp.refl _, KeysUp.refl _, KeysUp.put _ _ _⟩

/-- **The counters of the order**, `re` and `bo`: what the calculus `Raw.RB` stated (track M50 deleted it). -/
theorem reBo {α : Type} {m : CM Map α} (h : UpM m) : ∀ g x g', m g = some (x, g') → g.re ≤ g'.re ∧ g.bo ≤ g'.bo :=
  fun g x g' e => let u := up h g x g' e; ⟨u.re, u.bo⟩

/-- **The order off `drop`**: from a state that does not drop, the counters do not fall and `drop` stays off. -/
theorem off {α : Type} {m : CM Map α} (h : UpM m) {g g' : Gen Map} {x : α} (e : m g = some (x, g'))
    (hd : g.drop = false) : g.re ≤ g'.re ∧ g.bo ≤ g'.bo ∧ g'.drop = false :=
  let u := up h g x g' e; ⟨u.re, u.bo, u.drop.trans hd⟩

end UpM

/-- One step of the tactic `up`. -/
macro "gen_up_step" : tactic => `(tactic| first
  | exact UpM.pure' _ | exact UpM.re' | exact UpM.oo' | exact UpM.freshId' | exact UpM.idM' | exact UpM.get'
  | exact UpM.getCond' | exact UpM.emit' _ | exact UpM.addOps' _ _ | exact UpM.setTag' _ _ | exact UpM.emir' _ _
  | exact UpM.fail | exact UpM.crash | exact UpM.liftO' _ | exact UpM.proxy' _ _
  | apply UpM.bind' | apply UpM.ite' | split | intro _)

/-- Prove `UpM` of a computation built from the primitives. -/
macro "gen_up" : tactic => `(tactic| repeat gen_up_step)

/-! ## The walk bundles, at `UpM` -/

theorem up_quietSteps : QuietSteps (Map := Map) (fun _ _ m => UpM m) where
  pure := fun a => UpM.pure' a
  bind := fun hm hf => UpM.bind' hm hf
  fail := UpM.fail
  re := UpM.re'
  addOps := fun ops _ => UpM.addOps' _ ops

theorem up_needSteps : NeedSteps (Map := Map) (fun _ _ m => UpM m) (fun _ => True) where
  pure := fun a => UpM.pure' a
  bind := fun hm hf => UpM.bind' hm hf
  re := UpM.re'
  join := fun _ _ => UpM.emit' _
  kid := fun _ _ _ => UpM.emir' _ _

theorem up_forkSteps : ForkSteps (S := S) (Map := Map) (fun _ _ m => UpM m) (fun _ => True) (fun _ => True) where
  mono := fun h _ => h
  pure := fun a => UpM.pure' a
  bind := fun hm hf => UpM.bind' hm hf
  ooF := fun hf => UpM.bind' UpM.oo' hf
  fail := UpM.fail
  re := UpM.re'
  copyTag := fun _ _ => UpM.copyTag' _ _
  proxy := fun r o => UpM.proxy' r o
  join := fun _ _ => UpM.emit' _
  kid := fun _ _ _ => UpM.emir' _ _
  brz := fun _ _ _ => UpM.emit' _
  insertHop := fun _ _ _ => UpM.insertHop' _ _ _
  tree := fun _ => ⟨trivial, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial⟩

theorem up_getLaw : GetDropLaw (Map := Map) fun _ _ m => UpM m := fun _ hf => UpM.bind' UpM.get' hf

theorem up_proxyLaw : ProxyLaw (Map := Map) fun _ _ m => UpM m := fun r o => UpM.proxy' r o

theorem up_emitLaw : EmitLaw (Map := Map) fun _ _ m => UpM m := fun hf => UpM.bind' (UpM.emit' _) hf

theorem up_sectSteps [HoonMapKeys Map] : SectSteps (Map := Map) (fun _ _ m => UpM m) where
  get := UpM.get'
  setTag := fun _ _ => UpM.setTag' _ _
  sectStep := fun rid yes made acc k => UpM.sectStep' rid yes made acc k
  jabPar := fun _ _ => UpM.jabBlock' _ _
  jabLens := fun _ _ => UpM.jabBlock' _ _

/-! ## The helpers

Every walked helper in one line; `+forl` from its spec. -/

/-- **`+forl` from its spec** (`forl_eq`, track M35): `re` up by two, `bo` by three, three puts. -/
theorem up_forl (r o : Nat) : UpM (forl r o : CM Map (Nat × Nat)) :=
  Raw.Trip.ofRel fun g x g' e => by
    obtain ⟨-, rfl⟩ := forl_eq e
    refine ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_refl _, rfl, ?_, KeysUp.refl _, KeysUp.refl _⟩
    show KeysUp g.blocks (if g.drop then g.blocks else forlBlocks r o g)
    split
    · exact KeysUp.refl _
    · exact ((KeysUp.put _ _ _).trans (KeysUp.put _ _ _)).trans (KeysUp.put _ _ _)

theorem up_doneBlocks : UpM (doneBlocks : CM Map (Nat × Nat)) := by unfold doneBlocks; gen_up

theorem up_splitSure (sur : Sure S) (o : Nat) : UpM (splitSure sur o : CM Map (Sure S × Sure S)) :=
  qs_splitSure (E := fun _ => True) up_quietSteps sur trivial

theorem up_intoSure (axe : Nat) (sur : Sure S) (o : Nat) : UpM (intoSure axe sur o : CM Map (Sure S × Sure S)) :=
  qs_intoSure (E := fun _ => True) up_quietSteps axe sur trivial

theorem up_copyNeed : ∀ (a b : Need) (ops : List Pole), UpM (copyNeed a b ops : CM Map (Need × List Pole)) :=
  qs_copyNeed (E := fun _ => True) up_quietSteps

theorem up_sureRequireLook (sur : Sure S) : UpM (sureRequireLook sur : CM Map Need) :=
  qs_sureRequireLook (E := fun _ => True) up_quietSteps sur

theorem up_crashNeed (o : Nat) (atom : Sum Nat Nat) (ned : Need) : UpM (crashNeed o atom ned : CM Map Unit) :=
  qs_crashNeed (E := fun _ => True) up_quietSteps atom ned trivial

theorem up_medeLoop (o : Nat) : ∀ (som : Noun) (ned : Need), UpM (medeLoop o som ned : CM Map Unit) :=
  qs_medeLoop (E := fun _ => True) up_quietSteps (o := o) trivial

theorem up_kernLoop : ∀ (r : Nat) (ned : Need) (ops : List Pole), UpM (kernLoop r ned ops : CM Map (List Pole)) :=
  qs_kernLoop (E := fun _ => True) up_quietSteps

theorem up_kerf (nex : NextL S) : UpM (kerf nex : CM Map (Nat × Nat)) :=
  aw_kerf up_quietSteps (E := fun _ => True) (@up_getLaw Map _) (@up_proxyLaw Map _) (@up_emitLaw Map _) fun _ _ => trivial

theorem up_medeL (th : Jmp) (som : Noun) (laz : Lazy S) : UpM (medeL th som laz : CM Map Nat) :=
  aw_medeL up_quietSteps (E := fun _ => True) (@up_getLaw Map _) (@up_emitLaw Map _) fun _ _ => trivial

theorem up_collapseLazyAtomL (nex : NextL S) : UpM (collapseLazyAtomL nex : CM Map (Option (Nat × Nat))) :=
  aw_collapseLazyAtomL up_quietSteps (E := fun _ => True) (@up_getLaw Map _) (@up_proxyLaw Map _) (@up_emitLaw Map _) fun _ => trivial

theorem up_copyLazyL (o : Nat) : ∀ (a b : Lazy S), UpM (copyLazyL (Map := Map) o a b : CM Map (Lazy S)) :=
  fun a b => aw_copyLazyL up_quietSteps (E := fun _ => True) o a b trivial fun _ _ => trivial

theorem up_copyL (first : NextL S) (second : Lazy S) : UpM (copyL first second : CM Map (NextL S)) :=
  aw_copyL up_quietSteps (E := fun _ => True) (@up_emitLaw Map _) fun _ _ => trivial

theorem up_simpleNextL (goal : CGoalL S) : UpM (simpleNextL goal : CM Map (NextL S)) := by
  unfold simpleNextL; gen_up

theorem up_needOrdAllocRegs : ∀ (ord : NeedOrd), UpM (needOrdAllocRegs ord : CM Map Need) :=
  qs_needOrdAllocRegs (E := fun _ => True) up_quietSteps

theorem up_collapseHead (ned : Need) (there : Nat) : UpM (collapseHead ned there : CM Map (Nat × Nat)) := by
  unfold collapseHead; gen_up

theorem up_forkSure (sur : Sure S) (o o0 o1 : Nat) : UpM (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) :=
  fw_forkSure (E := fun _ => True) up_needSteps sur trivial trivial trivial

/-- **`+fork`** by the one walk of its loops: its spec (`forkL_spec`) gives the counters and `drop` at any mode, but
the keys of `blocks`, `tags` and `cond` only under the premises of `FkX` (`Ska/ForkSpec.lean`). -/
theorem up_forkL (nex : NextL S) (rc : Nat) : UpM (forkL nex rc : CM Map (NextL S × NextL S)) :=
  fw_forkL (E := fun _ => True) up_forkSteps (fun _ _ => trivial) trivial

theorem up_sectThread [HoonMapKeys Map] (rid o0end o1end : Nat) (cb cw : Map (Nat × List Nat)) :
    UpM (sectThread rid o0end o1end cb cw : CM Map Unit) :=
  aw_sectThread up_quietSteps.toBindSteps up_sectSteps (E := fun _ => True)

/-- **`+sect`** by the walk: its spec (`sect_spec`) holds only when the branches made no proxy and not dropping. -/
theorem up_sect [HoonMapKeys Map] (nex0 nex1 : NextL S) (o0end o1end : Nat) (rb : List Nat) (cb cw : Map (Nat × List Nat)) :
    UpM (sect nex0 nex1 o0end o1end rb cb cw : CM Map (Lazy S × Nat × Nat)) :=
  aw_sect up_quietSteps.toBindSteps up_sectSteps (E := fun _ => True) (@up_emitLaw Map _)

/-! ## The arms of the fork-free model (`CompModel.lean`): `run` on every nomm and goal (track M50, from `KD`) -/

theorem up_simpleNext (goal : CGoal S) : UpM (simpleNext goal : CM Map (Next S)) := by
  unfold simpleNext; gen_up

theorem up_bomb (miss : Option Nat) : UpM (bomb miss : CM Map (Next S)) := by unfold bomb; gen_up

theorem up_split (nex : Next S) : UpM (split nex : CM Map (Sure S × Sure S × Nat)) := by
  unfold split
  exact UpM.bind' (UpM.emit' _) fun _ => UpM.bind' (up_splitSure _ _) fun _ => by gen_up

theorem up_into (nex : Next S) (axe : Nat) : UpM (into nex axe : CM Map (Sure S × Sure S × Nat)) := by
  unfold into
  exact UpM.bind' (UpM.emit' _) fun _ => UpM.bind' (up_intoSure _ _ _) fun _ => by gen_up

theorem up_copy (first : Next S) (second : Sure S) : UpM (copy first second : CM Map (Next S)) := by
  unfold copy copyLazy
  exact UpM.bind' (UpM.emit' _) fun _ =>
    UpM.bind' (UpM.bind' (up_copyNeed _ _ _) fun _ => by gen_up) fun _ => by gen_up

theorem up_mede (th : Jmp) (som : Noun) (laz : Sure S) : UpM (mede th som laz : CM Map Nat) := by
  unfold mede
  exact UpM.bind' (UpM.emit' _) fun _ => UpM.bind' UpM.get' fun _ => UpM.ite' _ (UpM.pure' _)
    (UpM.bind' (up_sureRequireLook _) fun _ => UpM.bind' (up_medeLoop _ _ _) fun _ => UpM.pure' _)

theorem up_collapseLazyAtom (nex : Next S) : UpM (collapseLazyAtom nex : CM Map (Option (Nat × Nat))) := by
  unfold collapseLazyAtom
  refine UpM.ite' _ UpM.fail (UpM.ite' _ (UpM.pure' _) (UpM.bind' (up_sureRequireLook _) fun ned => ?_))
  refine UpM.bind' (by split <;> gen_up) fun p => ?_
  refine UpM.bind' UpM.get' fun _ => UpM.ite' _ (UpM.pure' _) (UpM.bind' (up_sureRequireLook _) fun ned' => ?_)
  split
  · gen_up
  · gen_up
  all_goals exact UpM.bind' (up_crashNeed _ _ _) fun _ => UpM.pure' _

theorem up_past (cod : Bell → Option Bool) (nex : Next S) (nom : Nomm) : UpM (past cod nex nom : CM Map (Next S)) := by
  unfold past; gen_up

/-- **`run` goes up the order**, on every nomm and goal. -/
theorem up_run : ∀ (nm : Nomm) (goal : CGoal S), UpM (run nm goal : CM Map (Next S)) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro goal
    unfold run
    refine UpM.bind' (by cases goal <;> gen_up) fun goal => ?_
    cases goal
    · exact UpM.bind' (UpM.emit' _) fun _ => UpM.bind' (ihq _) fun _ => UpM.bind' (up_past _ _ _) fun _ =>
        UpM.bind' (ihp _) fun _ => up_copy _ _
    · exact UpM.fail
    · exact UpM.bind' (up_split _) fun _ => UpM.bind' (up_past _ _ _) fun _ => UpM.bind' (ihq _) fun _ =>
        UpM.bind' (up_past _ _ _) fun _ => UpM.bind' (ihp _) fun _ => up_copy _ _
  | n0 ax =>
    intro goal
    unfold run
    refine UpM.ite' _ (up_bomb _) (UpM.bind' (up_simpleNext _) fun _ => UpM.ite' _ (UpM.pure' _) ?_)
    split <;> gen_up
  | n1 k =>
    intro goal
    unfold run
    cases goal
    · exact UpM.ite' _ (UpM.pure' _) (UpM.ite' _ (UpM.pure' _) (up_bomb _))
    · gen_up
    · exact UpM.bind' (up_mede _ _ _) fun _ => UpM.pure' _
  | n3 p ih =>
    intro goal
    unfold run
    cases goal
    · exact UpM.bind' UpM.re' fun _ => UpM.bind' (UpM.emit' _) fun _ => ih _
    · exact UpM.bind' up_doneBlocks fun _ => UpM.bind' UpM.re' fun _ => UpM.bind' (UpM.emit' _) fun _ => ih _
    · refine UpM.ite' _ (ih _) (UpM.bind' (up_collapseLazyAtom _) fun a => ?_)
      cases a
      · exact UpM.fail
      · exact UpM.bind' (up_forl _ _) fun _ => UpM.bind' UpM.re' fun _ => UpM.bind' (UpM.emit' _) fun _ => ih _
  | n4 p ih =>
    intro goal
    unfold run
    cases goal
    · exact UpM.bind' UpM.re' fun _ => UpM.bind' UpM.re' fun _ => UpM.bind' (UpM.emit' _) fun _ => ih _
    · exact UpM.bind' UpM.re' fun _ => UpM.bind' UpM.re' fun _ => UpM.bind' (UpM.emit' _) fun _ => ih _
    · refine UpM.bind' (up_collapseLazyAtom _) fun a => UpM.bind' (by cases a <;> gen_up) fun _ => ?_
      exact UpM.bind' UpM.re' fun _ => UpM.bind' (UpM.emit' _) fun _ => ih _
  | n5 p q ihp ihq =>
    intro goal
    unfold run
    refine UpM.bind' UpM.re' fun _ => UpM.bind' UpM.re' fun _ => UpM.bind' ?_ fun _ =>
      UpM.bind' (ihq _) fun _ => UpM.bind' (up_past _ _ _) fun _ => UpM.bind' (ihp _) fun _ => up_copy _ _
    cases goal
    · gen_up
    · exact UpM.bind' up_doneBlocks fun _ => UpM.emit' _
    · refine UpM.bind' (up_collapseLazyAtom _) fun a => ?_
      cases a
      · gen_up
      · exact UpM.bind' (up_forl _ _) fun _ => UpM.emit' _
  | n7 p q ihp ihq =>
    intro goal
    unfold run
    exact UpM.bind' (ihq _) fun _ => ihp _
  | n10 a v q ihv ihq =>
    intro goal
    unfold run
    exact UpM.bind' (up_simpleNext _) fun _ => UpM.bind' (up_into _ _) fun _ => UpM.bind' (up_past _ _ _) fun _ =>
      UpM.bind' (ihv _) fun _ => UpM.bind' (up_past _ _ _) fun _ => UpM.bind' (ihq _) fun _ => up_copy _ _
  | _ =>
    intro goal
    unfold run
    exact UpM.fail

end Comp
end SkaModel
end Formalization
