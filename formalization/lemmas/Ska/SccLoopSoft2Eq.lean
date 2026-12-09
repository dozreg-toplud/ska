import lemmas.Ska.SccLoopSoft2

/-! # Where `runLCS2` is `runLCS` (README Gaps 21.20)

`runLCS2` differs from `runLCS` at four places only: `%1` on `%next` (`medeLS` for
`liftS (medeL ..)`) and the `+collapse-lazy-atom` of `%3`, `%4`, `%5` on `%next`
(`collapseLazyAtomLS` for `liftS (collapseLazyAtomL ..)`); everything else is the same text.
Both differ only through `crashNeedS`, which is `crashNeed` at a block that is not soft.
`LiftsAt sm m n`: on every state whose soft map is `sm`, `m` is `liftS n`.  Proved:
* `crashNeedS_lifts`: at a block not in `sm`;
* `medeLoopS_lifts`: at a block not in `sm`, or where the constant fits the need (`medeOk`:
  track K's `MedeFits`, no atom where a cell is needed);
* `medeLS_lifts`: when every node of the lazy need is such a block (`LazyAll`), the walk's
  needs being those `sureRequireLook` gives;
* `collapseLazyAtomLS_lifts`: when no bond or fork block of the lazy need is soft and asks a
  cell (`colOk`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- No atom where the need is a cell: no `+crash-need` in `+mede` (track K's `MedeFits`). -/
def medeOk : Noun → Need → Bool
  | Noun.cell a b, Need.pair p q => medeOk a p && medeOk b q
  | Noun.cell a b, Need.both _ h t => medeOk a h && medeOk b t
  | Noun.atom _, Need.pair _ _ => false
  | Noun.atom _, Need.both _ _ _ => false
  | _, _ => true

/-- **The loop of `+mede` is a lift** at a block not soft, or where the constant fits. -/
theorem medeLoopS_lifts (sm : Map SoftCall) (o : Nat) :
    ∀ (som : Noun) (ned : Need), (HoonMap.get sm o = none ∨ medeOk som ned = true) →
      LiftsAt sm (medeLoopS o som ned) (medeLoop o som ned)
  | _, Need.none, _ => by unfold medeLoopS medeLoop; exact liftsAt_pure _ _
  | som, Need.this r, _ => by unfold medeLoopS medeLoop; exact liftsAt_lift _ _
  | Noun.atom n, Need.pair p q, h => by
    unfold medeLoopS medeLoop
    exact crashNeedS_lifts sm o _ _ (h.resolve_right (by simp [medeOk]))
  | Noun.cell a b, Need.pair p q, h => by
    unfold medeLoopS medeLoop
    have h' : medeOk (Noun.cell a b) (Need.pair p q) = true → medeOk a p = true ∧ medeOk b q = true :=
      fun hm => by simpa [medeOk] using hm
    exact liftsAt_bind (medeLoopS_lifts sm o a p (h.imp id fun hm => (h' hm).1)) fun _ =>
      medeLoopS_lifts sm o b q (h.imp id fun hm => (h' hm).2)
  | Noun.atom n, Need.both r h t, hh => by
    unfold medeLoopS medeLoop
    exact crashNeedS_lifts sm o _ _ (hh.resolve_right (by simp [medeOk]))
  | Noun.cell a b, Need.both r h t, hh => by
    unfold medeLoopS medeLoop
    have h' : medeOk (Noun.cell a b) (Need.both r h t) = true → medeOk a h = true ∧ medeOk b t = true :=
      fun hm => by simpa [medeOk] using hm
    exact liftsAt_bind (liftsAt_lift _ _) fun _ =>
      liftsAt_bind (medeLoopS_lifts sm o a h (hh.imp id fun hm => (h' hm).1)) fun _ =>
        medeLoopS_lifts sm o b t (hh.imp id fun hm => (h' hm).2)

/-- What `+mede` needs at a node: the block is not soft, or every need `sureRequireLook` gives
there fits the constant. -/
def medeAt (sm : Map SoftCall) (som : Noun) (o : Nat) (s : Sure S) : Prop :=
  HoonMap.get sm o = none ∨ ∀ (g : Gen Map) ned g', sureRequireLook s g = some (ned, g') → medeOk som ned = true

/-- **`medeLS` is `medeL` lifted** when every node of the lazy need is `medeAt` (at any root
block: the root is the block `+mede` emits). -/
theorem medeLS_lifts (sm : Map SoftCall) (th : Jmp) (som : Noun) (laz : Lazy S)
    (h : ∀ o, LazyAll (medeAt sm som) o laz) : LiftsAt sm (medeLS th som laz) (medeL th som laz) := by
  unfold medeLS medeL
  refine liftsAt_bind (liftsAt_lift _ _) fun o => liftsAt_get fun g => ?_
  by_cases hd : g.drop = true
  · simp only [hd, if_true]; exact liftsAt_pure _ _
  · simp only [hd, Bool.false_eq_true, if_false]
    refine liftsAt_bind (walkLazyS_lifts sm _ _ (medeAt sm som) ?_ o laz (h o)) (fun _ => liftsAt_pure _ _)
    intro o' s hP
    exact liftsAt_bind_dep (liftsAt_lift _ _) fun g a g' hs =>
      medeLoopS_lifts sm o' som a (hP.imp id fun hm => hm g a g' hs) g'

end Comp
end SkaModel
end Formalization
