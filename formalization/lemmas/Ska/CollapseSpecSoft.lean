import lemmas.Ska.CompLazyRun

/-!
# The soft state and `+collapse-lazy-atom` on it, with the lift from the plain run (track M47)

Moved unchanged, names and namespaces kept, from `CompCall`, `SccLoopSoft`, `SccLoopSoft2`, `SccLoopSoft2Eq`,
`CollapseArms`, `RawInvKern` and `Compiler/CompRunSoftLift2`, so that `CollapseSpec` states the spec on them.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

/-- `+$soft-call` (line 2999): the kind (`%call` 0, `%tail` 1, `%mean` 2),
the callee and its ring, its need with the call's registers, what it reads
first, the blocks `plain`, `head`, `last`, the product and the block after,
`aux` (the block of the epilogue of a deferred `%mean` and its hint; `~` for
a call), and the nouns to take apart with their needs. -/
structure SoftCall where
  kin : Nat
  b : Bell
  rin : Option Noun
  ned : Need
  sur : NeedOrd
  plain : Nat
  head : Nat
  last : Nat
  pro : Nat
  out : Nat
  aux : Option (Nat × Noun) := Option.none
  key : Option Noun := Option.none
  req : List (Nat × Need)

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **The state of `+run` with `soft.gen`.** -/
structure GenSf (Map : Type → Type) where
  g : Gen Map
  soft : Map SoftCall

/-- The arms of `+comp` that read or write `soft.gen` thread `GenSf`. -/
abbrev CMS (Map : Type → Type) := StateT (GenSf Map) Option

/-- `+soft-new` (line 5203): the entry `[kin b rin ned sur o o o pro out aux key ~]` at `o` (`aux` is
`~` for a call, `[epil body]` for a deferred `%mean`; `key` the memo key of the call). -/
def softNew (o kin : Nat) (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd) (pro out : Nat)
    (aux : Option (Nat × Noun) := Option.none) (key : Option Noun := Option.none) : CMS Map Unit := fun s =>
  some ((), ⟨s.g, HoonMap.put s.soft o ⟨kin, b, rin, ned, sur, o, o, o, pro, out, aux, key, []⟩⟩)

/-- A step of `CM` on the `Gen` part, `soft.gen` kept. -/
def liftS {α : Type} (m : CM Map α) : CMS Map α := fun s =>
  (m s.g).map fun p => (p.1, ⟨p.2, s.soft⟩)

/-- `(~(has by soft.gen) o)`. -/
def GenSf.isSoft (s : GenSf Map) (o : Nat) : Bool := (HoonMap.get s.soft o).isSome

/-- A step that reads the test `~(has by soft.gen)` of the current state. -/
def withSoft {α : Type} (k : (Nat → Bool) → CMS Map α) : CMS Map α := fun s => k s.isSoft s

/-- `head:(~(got by soft.gen) o)` (`+crash-need`, line 5989): the head block of the entry at `o`
(`+got:by` crashes on a missing entry). -/
def softHead (o : Nat) : CMS Map Nat := fun s => (HoonMap.get s.soft o).map fun c => (c.head, s)

/-- `+soft-ask` (line 5227): `[src ned]` in front of `req` of the entry at `o`, unless dropping
(`+jab:by` crashes on a missing entry). -/
def softAsk (o src : Nat) (ned : Need) : CMS Map Unit := fun s =>
  if s.g.drop then some ((), s) else
  (HoonMap.get s.soft o).map fun c => ((), ⟨s.g, HoonMap.put s.soft o { c with req := (src, ned) :: c.req }⟩)

mutual
/-- `+walk-lazy` in `CMS`. -/
def walkLazyS (f : Nat → Sure S → CMS Map Unit) : Nat → Lazy S → CMS Map Unit
  | o, mk s fk bd => do
    f o s
    if fk.isEmpty && bd.isEmpty then pure () else do
    walkForksS f fk
    walkBondsS f bd

def walkForksS (f : Nat → Sure S → CMS Map Unit) : List ((Nat × Lazy S) × (Nat × Lazy S)) → CMS Map Unit
  | [] => pure ()
  | ((oy, y), (on, n)) :: rest => do
    walkLazyS f oy y
    walkLazyS f on n
    walkForksS f rest

def walkBondsS (f : Nat → Sure S → CMS Map Unit) : List (Nat × Lazy S) → CMS Map Unit
  | [] => pure ()
  | (o, l) :: rest => do
    walkLazyS f o l
    walkBondsS f rest
end

/-- **`+crash-need`** (line 5967) reading `soft.gen`: at a soft block `+soft-ask` (for an
immediate after `[%imm n r]` into a new `r`, put into the HEAD block of the soft call,
`head:(~(got by soft.gen) o)`, where `+soft-emit` puts the moves that read it), elsewhere
`crashNeed`. -/
def crashNeedS (o : Nat) (atom : Sum Nat Nat) (ned : Need) : CMS Map Unit :=
  match atom with
  | Sum.inr p => withSoft fun sf => if sf o then softAsk o p ned else liftS (crashNeed o (Sum.inr p) ned)
  | Sum.inl n => do
      let r ← liftS re
      withSoft fun sf => if sf o then do
          let h ← softHead o
          liftS (addOps h [Pole.imm (A n) r]); softAsk o r ned
        else liftS (addOps o (Pole.imm (A n) r :: Pole.cel r :: (flattenNeed ned).map fun x => Pole.imm (A 0) x))

/-- The gate of `+collapse-lazy-atom` (line 5930) with `crashNeedS`. -/
def collapseGateS (r o : Nat) (oLaz : Nat) (sur : Sure S) : CMS Map Unit := do
  let ned ← liftS (sureRequireLook sur)
  match ned with
  | Need.none => pure ()
  | Need.this r' =>
    if r = r' then pure () else liftS (do
      let src ← (if oLaz = o then pure r else proxy r oLaz : CM Map Nat)
      addOps oLaz [Pole.mov src r'])
  | _ => do
    let src ← liftS (if oLaz = o then pure r else proxy r oLaz : CM Map Nat)
    crashNeedS oLaz (Sum.inr src) ned

/-- The register and block of `+collapse-lazy-atom` (lines 5901 to 5922). -/
def collapseHead (nedSure : Need) (there : Nat) : CM Map (Nat × Nat) :=
  match nedSure with
  | Need.this r => pure (r, there)
  | Need.none => do let r ← re; pure (r, there)
  | Need.pair _ _ => do
      let r ← re
      let o ← emit ⟨[], [], Termin.bom Option.none⟩
      pure (r, o)
  | Need.both r _ _ => do
      let o ← emit ⟨[], [], Termin.bom Option.none⟩
      pure (r, o)

/-- **`+collapse-lazy-atom`** (line 5895) reading `soft.gen`. -/
def collapseLazyAtomLS (nex : NextL S) : CMS Map (Option (Nat × Nat)) := do
  if nex.th.args ≠ [] then fun _ => Option.none else
  if noneEquivalentL nex.laz then pure Option.none else do
  let nedSure ← liftS (sureRequireLook nex.laz.sure)
  let (r, there) ← liftS (collapseHead nedSure nex.th.there)
  let s ← get
  if s.g.drop then pure (some (r, there)) else do
    walkLazyS (collapseGateS r there) there (mk ⟨Need.this r, nex.laz.sure.lok⟩ nex.laz.fork nex.laz.bond)
    pure (some (r, there))

/-- `liftS` that answered. -/
theorem liftS_some {α : Type} {m : CM Map α} {s s' : GenSf Map} {a : α} (h : liftS m s = some (a, s')) :
    ∃ g', m s.g = some (a, g') ∧ s' = ⟨g', s.soft⟩ := by
  unfold liftS at h
  obtain ⟨⟨a', g'⟩, e, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  exact ⟨g', e, rfl⟩

/-! ## The lift: `collapseLazyAtomLS` is `collapseLazyAtomL` where no walked block asks -/

/-- **`m` is `liftS n` on the states with soft map `sm`.** -/
def LiftsAt {α : Type} (sm : Map SoftCall) (m : CMS Map α) (n : CM Map α) : Prop :=
  ∀ g, m ⟨g, sm⟩ = (n g).map fun p => (p.1, ⟨p.2, sm⟩)

theorem liftsAt_lift {α : Type} (sm : Map SoftCall) (n : CM Map α) : LiftsAt sm (liftS n) n :=
  fun _ => rfl

theorem liftsAt_pure {α : Type} (sm : Map SoftCall) (a : α) : LiftsAt sm (pure a : CMS Map α) (pure a) :=
  fun _ => rfl

theorem liftsAt_bind {α β : Type} {sm : Map SoftCall} {m : CMS Map α} {n : CM Map α}
    {k : α → CMS Map β} {k' : α → CM Map β} (h : LiftsAt sm m n) (hk : ∀ a, LiftsAt sm (k a) (k' a)) :
    LiftsAt sm (m >>= k) (n >>= k') := by
  intro g
  show (m ⟨g, sm⟩).bind (fun p => k p.1 p.2) = ((n g).bind fun p => k' p.1 p.2).map _
  rw [h g]
  cases n g with
  | none => rfl
  | some p => exact hk p.1 p.2

/-- `liftsAt_bind` where the rest may use what the first step returned. -/
theorem liftsAt_bind_dep {α β : Type} {sm : Map SoftCall} {m : CMS Map α} {n : CM Map α}
    {k : α → CMS Map β} {k' : α → CM Map β} (h : LiftsAt sm m n)
    (hk : ∀ g a g', n g = some (a, g') → k a ⟨g', sm⟩ = (k' a g').map fun p => (p.1, ⟨p.2, sm⟩)) :
    LiftsAt sm (m >>= k) (n >>= k') := by
  intro g
  show (m ⟨g, sm⟩).bind (fun p => k p.1 p.2) = ((n g).bind fun p => k' p.1 p.2).map _
  rw [h g]
  cases hn : n g with
  | none => rfl
  | some p => exact hk g p.1 p.2 hn

theorem liftsAt_get {α : Type} {sm : Map SoftCall} {k : GenSf Map → CMS Map α} {k' : Gen Map → CM Map α}
    (h : ∀ g, LiftsAt sm (k ⟨g, sm⟩) (k' g)) : LiftsAt sm (get >>= k) (get >>= k') :=
  fun g => h g g

theorem liftsAt_withSoft {α : Type} {sm : Map SoftCall} {k : (Nat → Bool) → CMS Map α} {n : CM Map α}
    (h : LiftsAt sm (k fun o => (HoonMap.get sm o).isSome) n) : LiftsAt sm (withSoft k) n :=
  fun g => h g

/-- **`crashNeedS` is `crashNeed` at a block that is not soft.** -/
theorem crashNeedS_lifts (sm : Map SoftCall) (o : Nat) (a : Sum Nat Nat) (ned : Need)
    (ho : HoonMap.get sm o = none) : LiftsAt sm (crashNeedS o a ned) (crashNeed o a ned) := by
  cases a with
  | inr p =>
    unfold crashNeedS
    exact liftsAt_withSoft (by simp only [ho, Option.isSome_none]; exact liftsAt_lift _ _)
  | inl n =>
    unfold crashNeedS crashNeed
    exact liftsAt_bind (liftsAt_lift _ _) fun r =>
      liftsAt_withSoft (by simp only [ho, Option.isSome_none]; exact liftsAt_lift _ _)

mutual
/-- `P` at every node of a lazy need (the root at `o`, the forks and bonds at their blocks). -/
def LazyAll (P : Nat → Sure S → Prop) : Nat → Lazy S → Prop
  | o, mk s fk bd => P o s ∧ ForksAll P fk ∧ BondsAll P bd

def ForksAll (P : Nat → Sure S → Prop) : List ((Nat × Lazy S) × (Nat × Lazy S)) → Prop
  | [] => True
  | ((oy, y), (on, n)) :: rest => LazyAll P oy y ∧ LazyAll P on n ∧ ForksAll P rest

def BondsAll (P : Nat → Sure S → Prop) : List (Nat × Lazy S) → Prop
  | [] => True
  | (o, l) :: rest => LazyAll P o l ∧ BondsAll P rest
end

section walk
variable (sm : Map SoftCall) (f : Nat → Sure S → CMS Map Unit) (f' : Nat → Sure S → CM Map Unit)
  (P : Nat → Sure S → Prop)

mutual
/-- **`walkLazyS` is `walkLazy` lifted** when the gates are, at every node. -/
theorem walkLazyS_lifts (hf : ∀ o s, P o s → LiftsAt sm (f o s) (f' o s)) : ∀ (o : Nat) (l : Lazy S), LazyAll P o l →
    LiftsAt sm (walkLazyS f o l) (walkLazy f' o l)
  | o, mk s fk bd, h => by
    unfold walkLazyS walkLazy
    unfold LazyAll at h
    exact liftsAt_bind (hf o s h.1) fun _ => by
      by_cases hc : (fk.isEmpty && bd.isEmpty) = true
      · simp only [hc, if_true]; exact liftsAt_pure _ _
      · simp only [hc]
        exact liftsAt_bind (walkForksS_lifts hf fk h.2.1) fun _ => walkBondsS_lifts hf bd h.2.2

theorem walkForksS_lifts (hf : ∀ o s, P o s → LiftsAt sm (f o s) (f' o s)) : ∀ (l : List ((Nat × Lazy S) × (Nat × Lazy S))), ForksAll P l →
    LiftsAt sm (walkForksS f l) (walkForks f' l)
  | [], _ => by unfold walkForksS walkForks; exact liftsAt_pure _ _
  | ((oy, y), (on, n)) :: rest, h => by
    unfold walkForksS walkForks
    unfold ForksAll at h
    exact liftsAt_bind (walkLazyS_lifts hf oy y h.1) fun _ =>
      liftsAt_bind (walkLazyS_lifts hf on n h.2.1) fun _ => walkForksS_lifts hf rest h.2.2

theorem walkBondsS_lifts (hf : ∀ o s, P o s → LiftsAt sm (f o s) (f' o s)) : ∀ (l : List (Nat × Lazy S)), BondsAll P l →
    LiftsAt sm (walkBondsS f l) (walkBonds f' l)
  | [], _ => by unfold walkBondsS walkBonds; exact liftsAt_pure _ _
  | (o, l) :: rest, h => by
    unfold walkBondsS walkBonds
    unfold BondsAll at h
    exact liftsAt_bind (walkLazyS_lifts hf o l h.1) fun _ => walkBondsS_lifts hf rest h.2
end
end walk

/-- What `+collapse-lazy-atom` needs at a node: the block is not soft, or the need there is
`%none` / `%this` (no `+crash-need`). -/
def colAt (sm : Map SoftCall) (o : Nat) (s : Sure S) : Prop :=
  HoonMap.get sm o = none ∨ ∀ (g : Gen Map) ned g', sureRequireLook s g = some (ned, g') →
    (ned = Need.none ∨ ∃ r, ned = Need.this r)

/-- **The gate of `+collapse-lazy-atom` is a lift** at a `colAt` node. -/
theorem collapseGateS_lifts (sm : Map SoftCall) (r o oLaz : Nat) (s : Sure S) (hP : colAt sm oLaz s) :
    LiftsAt sm (collapseGateS r o oLaz s) (collapseGate r o oLaz s) := by
  unfold collapseGateS collapseGate
  refine liftsAt_bind_dep (liftsAt_lift _ _) fun g a g' hs => ?_
  have hc : a = Need.none ∨ (∃ r, a = Need.this r) ∨ HoonMap.get sm oLaz = none := by
    rcases hP with h | h
    · exact Or.inr (Or.inr h)
    · rcases h g a g' hs with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  cases a with
  | none => rfl
  | this r' =>
    by_cases hr : r = r'
    · simp only [hr, if_true]; rfl
    · simp only [hr, if_false]; rfl
  | pair p q =>
    have ho : HoonMap.get sm oLaz = none := by
      rcases hc with h | ⟨_, h⟩ | h <;> first | exact h | cases h
    exact liftsAt_bind (liftsAt_lift _ _) (fun src => crashNeedS_lifts sm oLaz _ _ ho) g'
  | both x p q =>
    have ho : HoonMap.get sm oLaz = none := by
      rcases hc with h | ⟨_, h⟩ | h <;> first | exact h | cases h
    exact liftsAt_bind (liftsAt_lift _ _) (fun src => crashNeedS_lifts sm oLaz _ _ ho) g'

/-- **`collapseLazyAtomLS` is `collapseLazyAtomL` lifted** when every node of the walked need
(the sure part `%this r` at any root block, the forks and bonds of `nex.laz`) is `colAt`. -/
theorem collapseLazyAtomLS_lifts (sm : Map SoftCall) (nex : NextL S)
    (h : ∀ r o, LazyAll (colAt sm) o (mk ⟨Need.this r, nex.laz.sure.lok⟩ nex.laz.fork nex.laz.bond)) :
    LiftsAt sm (collapseLazyAtomLS nex) (collapseLazyAtomL nex) := by
  unfold collapseLazyAtomLS collapseLazyAtomL
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha, if_pos ha]; intro g; rfl
  · rw [if_neg ha, if_neg ha]
    by_cases hn : noneEquivalentL nex.laz = true
    · rw [if_pos hn, if_pos hn]; exact liftsAt_pure _ _
    · rw [if_neg hn, if_neg hn]
      refine liftsAt_bind (liftsAt_lift _ _) fun nedSure => ?_
      refine liftsAt_bind (n := collapseHead nedSure nex.th.there) (liftsAt_lift _ _) fun ⟨r, there⟩ => ?_
      refine liftsAt_get fun g => ?_
      by_cases hd : g.drop = true
      · simp only [hd, if_true]; exact liftsAt_pure _ _
      · simp only [hd, Bool.false_eq_true, if_false]
        exact liftsAt_bind (walkLazyS_lifts sm _ _ (colAt sm)
          (fun o s hP => collapseGateS_lifts sm r there o s hP) there _ (h r there)) fun _ => liftsAt_pure _ _

end Comp

namespace Raw

variable {σ : Type}

theorem stateT_bind_some {α β : Type} {x : StateT σ Option α} {f : α → StateT σ Option β} {s : σ} {r : β × σ}
    (h : (x >>= f) s = some r) : ∃ a s', x s = some (a, s') ∧ f a s' = some r := by
  simp only [bind, StateT.bind] at h
  obtain ⟨⟨a, s'⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨a, s', h1, h2⟩

end Raw
end SkaModel

namespace Compiler

open SkaModel SkaModel.Comp Lazy

mutual
theorem lazyAll_of {S : Type} [HoonSet S] {P : Nat → Sure S → Prop} (h : ∀ o s, P o s) : ∀ (o : Nat) (l : Lazy S), LazyAll P o l
  | o, Lazy.mk s fk bd => by unfold LazyAll; exact ⟨h o s, forksAll_of h fk, bondsAll_of h bd⟩
theorem forksAll_of {S : Type} [HoonSet S] {P : Nat → Sure S → Prop} (h : ∀ o s, P o s) :
    ∀ (fk : List ((Nat × Lazy S) × (Nat × Lazy S))), ForksAll P fk
  | [] => by unfold ForksAll; trivial
  | ((oy, y), (on, n)) :: rest => by unfold ForksAll; exact ⟨lazyAll_of h oy y, lazyAll_of h on n, forksAll_of h rest⟩
theorem bondsAll_of {S : Type} [HoonSet S] {P : Nat → Sure S → Prop} (h : ∀ o s, P o s) : ∀ (bd : List (Nat × Lazy S)), BondsAll P bd
  | [] => by unfold BondsAll; trivial
  | (o, l) :: rest => by unfold BondsAll; exact ⟨lazyAll_of h o l, bondsAll_of h rest⟩
end

end Compiler
end Formalization
