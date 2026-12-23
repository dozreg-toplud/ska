import lemmas.Total.CodeClosed

/-!
# (BELLS) of the two caches of straights: the clause `CacheBells` (track SC, 2026-12-23)

`Total.StrClosed` (`lemmas/Total/CodeClosed.lean`) is FALSE as it is worded: `+compiled-mono` and `+compiled-nary`
return the CACHED straight on a hit (`lemmas/Ska/PokeModel.lean` 82..93), and `InvXN` says nothing of the bells of
the ops of an entry of `mono.cache` or `nary.cache` (only `OptOK`, "the key has code", and for `nary` the need).  A
state with `InvXN` whose `mono.cache` holds, at a bell `b` with code, a straight that ends in `%jmp a` for a bell
`a` with no code refutes it.

The clause that the statement needs is an INVARIANT of the state, beside `InvXN` (ruled by the coordinator,
2026-12-23):

* **`CacheBells st`**: every bell of a call op, of a call end and of a `%hmp` op of an entry of `mono.cache` and of
  `nary.cache` is reached, in the call graph of the code table, from the entry's key.
* **`cacheBells_empty`**: the empty state of the instance has it (`emptyN hot`: the state that the pill's core
  decodes to, `Frame.bridge_hd0`).

What keeps it is in `lemmas/Total/StrClosed.lean`: `strClosedB` (a `%dire` and a `%full` poke: the conclusion of
`StrClosed` AND `CacheBells` of the state behind) and `fastKeepsB` (a `%fast` poke: the caches are kept or
emptied).  A `%jets` poke is NOT covered: `pokeSF` has the case, the top does not issue it; it would need "the
`%jets` branch (`A.jetsPoke`, a parameter of the instance) only drops entries of the two caches and leaves
`long.code` as it is".
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **(BELLS) of the two caches of straights**: every bell of a call op, of a call end and of a `%hmp` op of an
entry is reached in the call graph from the entry's key. -/
def CacheBells (st : CSt M TM (JX M Regs) H (CRX M)) : Prop :=
  (∀ b s, Treap.get st.cache.mono b = some s → StrBells (fun a => CReach st.long.code b a) s) ∧
  (∀ b s, Treap.get st.cache.nary b = some s → StrBells (fun a => CReach st.long.code b a) s)

/-- **The empty state has `CacheBells`**: its two caches are empty. -/
theorem cacheBells_empty (hot : H) : CacheBells (M := M) (emptyN hot) :=
  ⟨fun b s h => by simp [emptyN, Treap.get_empty] at h, fun b s h => by simp [emptyN, Treap.get_empty] at h⟩

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.cacheBells_empty
