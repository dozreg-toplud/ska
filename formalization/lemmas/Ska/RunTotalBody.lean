import lemmas.Ska.RunTotal
import lemmas.Ska.RawInvCLPair
import lemmas.Ska.ForkWalk

/-!
# The body frame of the composite steps (track W26; track W27b)

The soft run's invariant `SoftHeads` keeps, at every entry, the shapes `+soft-emit` asks
(`SoftEntG`), along the frame `FrOff` of every step (`OkUp`).  `FrOff` lets an untagged old block
gain ops in front (`+add-ops`), so it cannot keep `last`'s empty body, the one item `MemFinS2` still
asks (`Comp.SoftRest`).  W21 section 7.1 (route (a)): a second frame, **`FrB E g g'`**: off a set `E`
of labels, an untagged block below the old label counter stays untagged and keeps its body.
`FrB`, its frame lemmas (`FrB.refl`, `mono`, `trans`, `tagged`, `fresh`, `of_get`, `of_eq`,
`body_up`), the primitives (`frB_re`, `_oo`, `_emit`, `_emir`, `_setTag`, `_proxy`, `_addOps`,
`_onlyRe`, `_sureRequireLook`) and the class **`FB E m`** (every run of `m` has `FrB E`; `FB.bind'`,
`bindF` (a step off labels the first made), `ooF`, `emitF`, `ite'`, `copyTag'`, `insertHop'`,
`jabBlock'`, `foldlM'`, the tactic `fbb`; `fb_kernLoop`) are in `RunTotal.lean` (track W27b moved
them there, beside `FrOff`, for the switch of `OkUp`).

Here, as partial correctness (`FB`, no precondition; the written labels are in the set):

* Track M16: `FB` has the laws of the quiet steps (`fb_quietSteps`, `RunTotal.lean`) and of `+sect`
  (`fb_sectSteps`), and the walks below are instances of the walks of `Ska/ArmWalkNeed.lean` and
  `Ska/ArmWalk.lean`: `fb_walkLazy` (a walk whose gate has the frame at every node has it),
  `fb_crashNeed` (at its block), `fb_needOrdAllocRegs`, `fb_copyLazyL` (at the root and at the tree's
  entries), the arms `fb_splitL`, `fb_intoL`, `fb_copyL`, `fb_kerf`, `fb_lazyShut`, `fb_medeL`,
  `fb_collapseGate`, `fb_sectThread`, `fb_sect`.
* `fb_forkSure` (at the two kids).  `fb_forkLoop`, `fb_forkForks`, `fb_forkBonds`, `fb_forkSure`,
  `fb_forkL` (at the kids, the tree's entries, and labels it makes) are instances (`fb_forkSteps`) of the one walk
  of `+fork`'s loops, `Ska/ForkWalk.lean` (track M12; `fb_entries_mk` / `_fork` / `_bond` moved there).
* The arms: `fb_splitL`, `fb_intoL`, `fb_copyL` (at the need's entries), `fb_kerf`, `fb_lazyShut`,
  `fb_medeL`, `fb_collapseGate` (at its node), `fb_forkL`
  (at the entries), and off ANY set: `fb_pastL`, `fb_pastIfL`, `fb_lazyBound`, `fb_simpleNextL`,
  `fb_bombL`, `fb_forl`, `fb_doneBlocks`, `fb_getCond`, `fb_sectThread` (it changes parameters and
  ends only), `fb_sect`.

Track W27c: `OkUp` asks the body frame of the run (off its set and the labels tagged at the start),
and every site passes the `FB` of its step (`OkUp.up` / `OkUp.grow` / `LiftRet.ok`; `fbany` for the
steps that write no body); entries are tagged under `LOK`, and writes at a block the arm made before
go into the `ok` set (`OkUp.grow`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

section Prim
variable {E : Nat → Prop} {g g' : Gen Map}

/-- **A walk whose gate has the frame off `E` at every node**, as `FB` (track W27b; an instance of
`aw_walkLazy`, `Ska/ArmWalk.lean`, track M16). -/
theorem fb_walkLazy {f : Nat → Sure S → CM Map Unit} {o : Nat} {l : Lazy S}
    (hf : ∀ e ∈ (o, l) :: entries l, FB E (f e.1 e.2.sure)) : FB E (walkLazy f o l : CM Map Unit) :=
  aw_walkLazy fb_quietSteps.toBindSteps o l hf

end Prim

/-! ## The need steps (track W27b) -/

section Need
variable {E : Nat → Prop}

theorem fb_crashNeed {o : Nat} (atom : Sum Nat Nat) (ned : Need) (ho : E o) : FB E (crashNeed o atom ned : CM Map Unit) :=
  qs_crashNeed fb_quietSteps atom ned ho

theorem fb_needOrdAllocRegs : ∀ (ord : NeedOrd), FB E (needOrdAllocRegs ord : CM Map Need) :=
  qs_needOrdAllocRegs fb_quietSteps

/-- **`FB` has the laws of `+fork`'s steps** (`ForkSteps`, `Ska/ForkWalk.lean`): its loops are instances of the
one walk `fw_forkLoop`. -/
theorem fb_forkSteps : ForkSteps (S := S) (Map := Map) (fun E _ m => FB E m) (fun _ => True) (fun _ => True) where
  mono := fun h hE => h.mono hE
  pure := fun a => FB.pure' a
  bind := fun hm hf => FB.bind' hm hf
  ooF := fun hf => FB.ooF hf
  fail := FB.fail
  re := FB.re'
  copyTag := fun _ h => FB.copyTag' h
  proxy := fun r o => FB.proxy' r o
  join := fun _ _ => FB.emit' _
  kid := fun _ _ h => FB.emir' _ h
  brz := fun _ _ _ => FB.emit' _
  insertHop := fun _ ha h2 => FB.insertHop' ha h2
  tree := fun _ => ⟨trivial, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial⟩

theorem fb_forkSure {o o0 o1 : Nat} (sur : Sure S) (h0 : E o0) (h1 : E o1) :
    FB E (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) :=
  fw_forkSure (fb_forkSteps (S := S)).toNeedSteps sur trivial h0 h1

end Need

/-! ## The walks over lazy needs (track W27b): each writes at its root and at the tree's entries -/

section Loops

variable {E : Nat → Prop}

/-- `+copy-lazy` writes at `o` and at the entries of `first` (the walk `aw_copyLazyL`, `Ska/ArmWalk.lean`). -/
theorem fb_copyLazyL : ∀ (o : Nat) (a b : Lazy S), E o → (∀ e ∈ entries a, E e.1) → FB E (copyLazyL o a b : CM Map (Lazy S)) :=
  aw_copyLazyL fb_quietSteps

/-- `+fork`'s loop writes its kids `o0`, `o1`, re-points the tree's entries (`+insert-hop`), and
writes and tags only labels it makes (the walk `fw_forkLoop`). -/
theorem fb_forkLoop (rc : Nat) : ∀ (l : Lazy S) (E : Nat → Prop) (o o0 o1 : Nat), E o0 → E o1 →
    (∀ e ∈ entries l, E e.1) → FB E (forkLoop rc l o o0 o1 : CM Map (Lazy S × Lazy S)) :=
  fun l E o o0 o1 h0 h1 he => fw_forkLoop fb_forkSteps rc l E o o0 o1 h0 h1 he trivial

theorem fb_forkForks (rc : Nat) : ∀ (l : List (ForkE S)) (E : Nat → Prop), (∀ e ∈ forkEntries l, E e.1) →
    FB E (forkForks rc l : CM Map (List (ForkE S) × List (ForkE S))) :=
  fun l E h => fw_forkForks fb_forkSteps rc l E h fun _ _ => ⟨trivial, trivial⟩

theorem fb_forkBonds (rc : Nat) : ∀ (l : List (Nat × Lazy S)) (E : Nat → Prop), (∀ e ∈ bondEntries l, E e.1) →
    FB E (forkBonds rc l : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) :=
  fun l E h => fw_forkBonds fb_forkSteps rc l E h fun _ _ => trivial

end Loops

/-! ## The arms (track W27b): partial correctness of the body frame -/

section Arms
variable {E : Nat → Prop}

/-- `+split` writes at its fresh block and at the need's entries (the walks of `Ska/ArmWalk.lean`, track M16). -/
theorem fb_splitL {nex : NextL S} (he : ∀ e ∈ entries nex.laz, E e.1) :
    FB E (splitL nex : CM Map (Lazy S × Lazy S × Nat)) :=
  aw_splitL fb_quietSteps (fun hf => FB.emitF hf) he

theorem fb_intoL {nex : NextL S} {axe : Nat} (he : ∀ e ∈ entries nex.laz, E e.1) :
    FB E (intoL nex axe : CM Map (Lazy S × Lazy S × Nat)) :=
  aw_intoL fb_quietSteps (fun hf => FB.emitF hf) he

/-- `+copy` writes at its fresh block and at the entries of `first`. -/
theorem fb_copyL {first : NextL S} {second : Lazy S} (he : ∀ e ∈ entries first.laz, E e.1) :
    FB E (copyL first second : CM Map (NextL S)) :=
  aw_copyL fb_quietSteps (fun hf => FB.emitF hf) he

theorem fb_pastL (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) :
    FB E (pastL cod nex nom region : CM Map (NextL S)) := by
  unfold pastL
  refine FB.ite' _ (FB.pure' _) ?_
  split
  · exact FB.fail
  · exact FB.pure' _
  · exact FB.emitF fun o => FB.bind' (FB.setTag' _ (Or.inr rfl)) fun _ => FB.pure' _

theorem fb_pastIfL (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) :
    FB E (pastIfL snd nex nom region : CM Map (NextL S)) := by
  unfold pastIfL
  exact FB.ite' _ (FB.pure' _) (FB.emitF fun o => FB.bind' (FB.setTag' _ (Or.inr rfl)) fun _ => FB.pure' _)

theorem fb_lazyBound (nex : NextL S) (region : List Nat) : FB E (lazyBound nex region : CM Map (NextL S)) := by
  unfold lazyBound
  exact FB.emitF fun o => FB.bind' (FB.setTag' _ (Or.inr rfl)) fun _ => FB.ite' _ (FB.pure' _) FB.fail

theorem fb_simpleNextL (goal : CGoalL S) : FB E (simpleNextL goal : CM Map (NextL S)) := by
  unfold simpleNextL
  split <;> fbb

theorem fb_bombL (miss : Option Nat) : FB E (bombL miss : CM Map (NextL S)) := by unfold bombL; fbb

theorem fb_forl (r o : Nat) : FB E (forl r o : CM Map (Nat × Nat)) := by unfold forl; fbb

theorem fb_doneBlocks : FB E (doneBlocks : CM Map (Nat × Nat)) := by unfold doneBlocks; fbb

theorem fb_getCond : FB E (getCond : CM Map (Map (Nat × List Nat))) := fun g x g' e => by
  cases e; exact FrB.refl E g

theorem fb_kerf {nex : NextL S} (he : ∀ e ∈ entries nex.laz, E e.1) : FB E (kerf nex : CM Map (Nat × Nat)) :=
  aw_kerf fb_quietSteps (fun _ hs => FB.bind' FB.get' hs) (fun r o => FB.proxy' r o) (fun hf => FB.emitF hf) he

theorem fb_lazyShut {o : Nat} {laz : Lazy S} (ho : E o) (he : ∀ e ∈ entries laz, E e.1) :
    FB E (lazyShut o laz : CM Map (Lazy S)) :=
  aw_lazyShut fb_quietSteps (fun _ hs => FB.bind' FB.get' hs) (fun r o => FB.proxy' r o) ho he

/-- `+mede` writes at its fresh block and at the need's entries. -/
theorem fb_medeL {th : Jmp} {som : Noun} {laz : Lazy S} (he : ∀ e ∈ entries laz, E e.1) :
    FB E (medeL th som laz : CM Map Nat) :=
  aw_medeL fb_quietSteps (fun _ hs => FB.bind' FB.get' hs) (fun hf => FB.emitF hf) he

theorem fb_collapseGate {r o oLaz : Nat} {sur : Sure S} (ho : E oLaz) :
    FB E (collapseGate r o oLaz sur : CM Map Unit) :=
  aw_collapseGate fb_quietSteps (fun r o => FB.proxy' r o) ho

/-- `+fork` writes its two fresh kids, re-points the need's entries, and makes the rest. -/
theorem fb_forkL {nex : NextL S} {rc : Nat} (he : ∀ e ∈ entries nex.laz, E e.1) :
    FB E (forkL nex rc : CM Map (NextL S × NextL S)) := fw_forkL fb_forkSteps he trivial

theorem fb_sectStep {rid : Nat} {yes : Bool} {made : Map (Nat × List Nat)} (acc : SectAcc Map) (k : Nat) :
    FB E (sectStep rid yes made acc k : CM Map (SectAcc Map)) :=
  FB.of_eq fun g x g' e => by
    unfold sectStep at e
    split at e
    · cases e; exact ⟨rfl, rfl, rfl⟩
    · split at e
      · cases e; exact ⟨rfl, rfl, rfl⟩
      · split at e
        · cases e; exact ⟨rfl, rfl, rfl⟩
        · cases e; exact ⟨rfl, rfl, rfl⟩

/-- **`FB` has the laws of `+sect`** (`SectSteps`, `Ska/ArmWalk.lean`): `fb_sectThread` and `fb_sect` are instances
of its walks (track M16). -/
theorem fb_sectSteps : SectSteps (Map := Map) (fun E _ m => FB E m) where
  get := FB.get'
  setTag := fun r h => FB.setTag' r h
  sectStep := fun _ _ _ a k => fb_sectStep a k
  jabPar := fun _ _ => FB.jabBlock' fun b b' h => by cases h; rfl
  jabLens := fun _ _ => FB.jabBlock' fun _ _ h => lensHop_body h

/-- **The thread of `+sect` keeps every body**: it changes the join's parameters and the ends'
arguments only. -/
theorem fb_sectThread [HoonMapKeys Map] {rid o0end o1end : Nat} {cB cW : Map (Nat × List Nat)} :
    FB E (sectThread rid o0end o1end cB cW : CM Map Unit) :=
  aw_sectThread fb_quietSteps.toBindSteps fb_sectSteps

/-- **`+sect` writes and tags only its two fresh blocks**, and keeps every body. -/
theorem fb_sect [HoonMapKeys Map] {nex0 nex1 : NextL S} {o0end o1end : Nat} {rb : List Nat}
    {cB cW : Map (Nat × List Nat)} : FB E (sect nex0 nex1 o0end o1end rb cB cW : CM Map (Lazy S × Nat × Nat)) :=
  aw_sect fb_quietSteps.toBindSteps fb_sectSteps (fun hf => FB.emitF hf)

end Arms

#check @FB
#check @FB.bindF
#check @FB.ooF
#check @FB.emitF
#check @fb_walkLazy
#check @fb_copyLazyL
#check @fb_forkLoop
#check @fb_splitL
#check @fb_intoL
#check @fb_copyL
#check @fb_pastL
#check @fb_pastIfL
#check @fb_lazyBound
#check @fb_simpleNextL
#check @fb_forl
#check @fb_doneBlocks
#check @fb_kerf
#check @fb_lazyShut
#check @fb_medeL
#check @fb_collapseGate
#check @fb_forkL
#check @fb_sectThread
#check @fb_sect
#check @fb_needOrdAllocRegs
#print axioms fb_forkL
#print axioms fb_sect
#print axioms fb_copyL


/-- (track W27c) `FB` off any set of a step that writes no body: the primitives (`fbb`) and the
arms above that write none (the argument a site of `OkUp.up` / `OkUp.grow` / `LiftRet.ok` passes). -/
macro "fbany" : tactic => `(tactic| first
  | exact fb_simpleNextL _ | exact fb_pastL _ _ _ _ | exact fb_pastIfL _ _ _ _ | exact fb_lazyBound _ _
  | exact fb_bombL _ | exact fb_forl _ _ | exact fb_doneBlocks | exact fb_getCond | exact fb_needOrdAllocRegs _
  | exact FB.sureRequireLook' _ | exact fb_sect | fbb)

#check @FrB.trans
#check @FrB.tagged
#check @FrB.fresh
#check @body_up
#check @frB_emit
#check @frB_emir
#check @frB_setTag
#check @frB_proxy
#check @frB_addOps
#check @frB_sureRequireLook
#print axioms frB_addOps

end Comp
end SkaModel
end Formalization
