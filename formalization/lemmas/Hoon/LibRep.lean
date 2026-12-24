module

public import lemmas.Hoon.RepBy
import all lemmas.Pill.Arm.By
/-!
`+rep:by` / `+rep:in` with a gate that MAY CRASH and is linked only along the run (track LIB, run two).

`rep_gate` (`lemmas/Hoon/RepBy.lean`) asks a total gate, linked at every noun.  A gate of the compiler is linked
only at the encodings of the members and of the states of the model, and only where its model returns.
`rep_gate_M` says nothing about the gate: the Nock of `+rep` on any noun is `repM` of the gate's own Nock (the
node, then the left subtree, then the right subtree; a crash of the gate is a crash of the fold).  `repM_tree`:
on a tree that is the monadic left fold over the pre-order.
-/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock Pill

/-- `+rep` with a gate that may crash, as the Nock computes it. -/
def repM (g : Noun → Noun → Option Noun) : Noun → Noun → Option Noun
  | Noun.atom 0, acc => some acc
  | Noun.cell n (Noun.cell l r), acc => (g n acc).bind fun a => (repM g l a).bind (repM g r)
  | _, _ => none

theorem rep_loop_M (B ctx bp e bc : Noun) : ∀ (a acc : Noun),
    nock (C by.rep.loop (C by.rep.battery (C (C bp (C (C e acc) bc)) (C B (C a ctx)))))
      by.rep.loop = repM (fun x acc => nock (C bp (C (C x acc) bc)) bp) a acc
  | Noun.atom 0, acc => by
    nock_open by.rep.loop; simp [nock_exec, repM]
  | Noun.atom (k + 1), acc => by
    nock_open by.rep.loop; simp [nock_exec, repM]
  | Noun.cell n (Noun.atom k), acc => by
    nock_open by.rep.loop
    cases e1 : nock (C bp (C (C n acc) bc)) bp <;> simp [nock_exec, repM, e1]
  | Noun.cell n (Noun.cell l r), acc => by
    have hl := fun x => rep_loop_M B ctx bp e bc l x
    have hr := fun x => rep_loop_M B ctx bp e bc r x
    nock_open by.rep.loop
    cases e1 : nock (C bp (C (C n acc) bc)) bp with
    | none => simp [nock_exec, repM, e1]
    | some a1 => simp [nock_exec, repM, e1, hl, hr, tap_bind_bind]

/-- Slamming the gate `rep` of a door `[B a ctx]` on the gate `[bp [e acc] bc]`, whatever the gate. -/
theorem rep_gate_M (B ctx bp e acc bc a : Noun) :
    nock (C by.rep.battery (C (C bp (C (C e acc) bc)) (C B (C a ctx)))) by.rep.battery
      = repM (fun x acc => nock (C bp (C (C x acc) bc)) bp) a acc := by
  nock_open by.rep.battery
  simp only [nock_exec, rep_loop_M B ctx bp e bc a acc]

/-- On a tree, `repM` is the monadic left fold over the pre-order. -/
theorem repM_tree (g : Noun → Noun → Option Noun) {a : Noun} (h : Tree a) :
    ∀ acc, repM g a acc = (preorder a).foldlM (fun acc x => g x acc) acc := by
  induction h with
  | nil => intro acc; rfl
  | @node n l r _ _ ihl ihr =>
    intro acc
    have er : repM g r = fun x => (preorder r).foldlM (fun acc x => g x acc) x := funext ihr
    simp only [repM, preorder, List.foldlM_cons, List.foldlM_append, ihl, er]
    rfl

end Hoon
end Formalization

end
