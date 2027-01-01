import proofs.Link.Poke.Roll

/-!
# The OUT tie of a `%fast` poke: the noun that the gate leaves is the bridge's noun of the model's new state


`Top.pokeArm s pend ovo` (`proofs/Link/State/PokeArm.lean`) returns the product, the new state of the model and the
new frame slot `pend.jets` (`Jug.pendNext`); the link of the gate `s2/poke/$` asks that the Nock's new core has
`Frame.stNoun` of these at axis 14.  For a `%fast` poke, here is what the model returns, read backwards, and the
noun of the new state written as the Nock builds it:

* **`fastPokeN_some`**: where `Total.fastPokeN` returns, the roll returned registrations `reg'`, and the value is
  that of the branch taken (no reset: the registrations written into `jets`; reset: `coleUpdate` over the bells of
  the code table returned `cole`, and the five caches are emptied iff `call.cole` changed);
* `lrestNoun`: the nouns of `long-ska` and of the state by their parts (all by
  `rfl`: the four fields `root core batt arms` of `Regs.toNoun` are the four of `jetsNoun` at `XN.fresh reg`);
* `cole_test`, `cacheNoun_drop`: the test `!=(cole call.cole..)` of the Hoon on nouns is the
  model's test on `~(tap by)`, and the noun of the emptied cache;
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Fast

open Nock Pill Hoon SkaModel Formalization.SkaModel.Total Formalization.Compiler
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Comp Formalization.SkaModel.Raw
open Formalization.SkaModel.Frame Formalization.SkaModel.Top Formalization.SkaModel.Jug
open Formalization.Link.State
open Formalization.SkaModel.Glue (libP)

/-! ## What the model returns -/

/-- **A `%fast` branch of the model that returns, read backwards.** -/
theorem fastPokeN_some {st : SX} {rs : Bool} {p : Noun}
    {q : JX FinMap Regs × PokeM.Cache FinMap RawStGenCheck.TM (CRX FinMap)} (h : fastPokeN st rs p = some q) :
    ∃ reg', fastRoll p (fastReg0 st rs) = some reg' ∧
      ((rs = false ∧ q = ({ st.jets with reg := XN.fresh reg' }, st.cache)) ∨
        (rs = true ∧ ∃ cole : FinMap Bell Ring,
          coleUpdate (XN.core reg') (XN.arms reg') (fun _ _ => false) (allSeeks st.long.code) Treap.empty = some cole ∧
          q = ({ st.jets with reg := XN.fresh reg', cole := cole },
            if Treap.tap cole = Treap.tap st.jets.cole then st.cache else dropCache st.cache))) := by
  unfold fastPokeN at h
  cases hr : fastRoll p (if rs then Regs.empty else XN.fresh st.jets.reg) with
  | none => rw [hr] at h; cases h
  | some reg =>
    rw [hr] at h
    simp only [Option.bind_some] at h
    refine ⟨reg, hr, ?_⟩
    cases rs with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
      exact Or.inl ⟨rfl, h.symm⟩
    | true =>
      simp only [ite_true] at h
      cases hc : coleUpdate (XN.core reg) (XN.arms reg) (fun _ _ => false) (allSeeks st.long.code)
          (Treap.empty : FinMap Bell Ring) with
      | none => rw [hc] at h; cases h
      | some cole =>
        rw [hc] at h
        simp only [Option.map_some, Option.some.injEq] at h
        exact Or.inr ⟨rfl, cole, rfl, h.symm⟩

/-! ## The nouns by their parts -/

/-- `long-ska` past `jets`: `[memo code calls vars held seek]` (`held` is a field of the model's `JX`). -/
noncomputable def lrestNoun (L : LongB FinMap) (j : JX FinMap Regs) : Noun :=
  C (memoNoun L.memo) (C (codeNoun L.code)
    (C (FinMap.toNoun (fun e => FinMap.setNoun e.calls) L.code)
      (C (FinMap.toNoun FinMap.setNoun L.vars)
        (C (FinMap.toNoun heldNoun j.held) (FinMap.toNoun (fun e => e.seek.toNoun) L.code)))))

/-! ## The test of the caches -/

/-- **The Hoon's test `=(cole call.cole..)` on the nouns is the model's test on `~(tap by)`.** -/
theorem cole_test (c c' : FinMap Bell Ring) :
    FinMap.toNoun Ring.toNoun c = FinMap.toNoun Ring.toNoun c' ↔ Treap.tap c = Treap.tap c' := by
  constructor
  · intro h
    have e : c = c' := toNoun_inj' Ring.toNoun_inj h
    rw [e]
  · intro h
    have e : c = c' := tap_eq_ext h
    rw [e]

/-- **The noun of the cache with `nary`, `mono`, `rets`, `inl`, `sure` emptied.** -/
theorem cacheNoun_drop (c : PokeM.Cache FinMap RawStGenCheck.TM (CRX FinMap)) :
    cacheNoun (dropCache c) = C (A 0) (C (A 0) (C (FinMap.toNoun FinMap.setNoun c.sccs) (C (A 0) (C (A 0) (A 0))))) := by
  have e : ∀ {κ ν : Type} [TKey κ] (f : ν → Noun), FinMap.toNoun f (Treap.empty : FinMap κ ν) = A 0 :=
    fun f => toNoun_of_none (fun _ => rfl)
  simp only [cacheNoun, dropCache, e]

end Fast
end Link
end Formalization
