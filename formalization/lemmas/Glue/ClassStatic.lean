import lemmas.Glue.GateTableLeaves
import lemmas.Glue.OneStatMem
import lemmas.Glue.TabNeed

/-!
# The static classes at every pair of a table with the code table's invariants (track K53)

`OneCls cf L COLE h b` (the class `OneTabCls` at the table's own environment and the nomm of
`+inlined`; outside it the record of `+compile-unary` is the leaf `TableLeaves.oneOut`) is a THEOREM
at every key `b` of the code table, from
* the invariants of the code table that the reached states have: `CodeClosed`, `InfoCalls`,
  `TrapCalls` and `Bake.NoAx0` of every entry (`invB_noAx0`), and
* ONE fact of the table model, of kind M2 (the model's totality): the table has a state at every
  key that is not a one-bell bell, i.e. the model's loop on every swept SCC answers at some fuel
  (`tabOf_run_iff`).
The shape is `inlSt_noAx0` (K52's M0), the needs are `tabNeed_done` / `tabNeed_some` (K52's M1,
which turned out to be this M2 fact at the callee and nothing at a one-bell callee).  So under the
loop's totality the leaf `oneOut` (asked under `¬ OneCls`) is asked at no pair.
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

open Classical in
/-- **`OneCls` at every key of the code table** (track K53): K52's 4.2 assembled.  `hst` is the
one hypothesis that is not an invariant of the reached states: the model's loop on a swept SCC
answers (asked at the keys that are not `doneT`; only the direct callees and traps of `inl b` are
read). -/
theorem oneCls_of_states (cf : Nat) {L : LongB FinMap} {COLE h : Noun} {b : Bell}
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code)
    (hax : ∀ c e, FinMap.get L.code c = some e → NoAx0 e.nomm)
    (hbk : ∃ e, FinMap.get L.code b = some e)
    (hst : ∀ c, (∃ e, FinMap.get L.code c = some e) → doneT L c = false → ∃ s, tabSt cf L c = some s) :
    OneCls cf L COLE h b := by
  intro e nm he hn
  have hneed : ∀ c, ((∃ key, (c, key) ∈ Comp.callInfos nm) ∨ c ∈ Comp.trapBells nm) →
      ∃ nb, (tabOf cf).need L h c = some nb := by
    intro c hc
    have hck := (calleeOf_inl cf hC hI hT (inlSt_inlOf hC hbk hn) hc).2
    cases hd : doneT L c with
    | true => exact tabNeed_done cf L h hd
    | false =>
      obtain ⟨s, hs⟩ := hst c hck hd
      exact tabNeed_some cf L h hs (mem_sccL.2 ⟨hck, Compiler.Reach.refl c, Compiler.Reach.refl c⟩)
  refine oneTabCls_of_noAx0 (Compiler.inlSt_noAx0 hax hn) ?_
  have h0 := hintAll_of_bells (R := fun c => ∃ nb, (tabOf cf).need L h c = some nb)
    (T := fun c => ∃ nb, (tabOf cf).need L h c = some nb) nm Option.none
    (fun c hc => hneed c (Or.inl (callBells_infos nm c hc))) (fun c hc => hneed c (Or.inr hc))
  exact hintAll_and
    (fun ms p q c k a _ => by
      obtain ⟨nb, hnb⟩ := a
      rw [hnb]
      rcases k with _ | (x | ⟨x, y⟩) <;> exact ⟨_, rfl⟩)
    (fun c k a _ => Or.inr a) nm Option.none h0 h0

#check @oneCls_of_states
#print axioms oneCls_of_states

end Glue
end SkaModel
end Formalization
