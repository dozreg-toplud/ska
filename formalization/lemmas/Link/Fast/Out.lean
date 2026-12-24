import lemmas.Link.Fast.Roll

/-!
# The OUT tie of a `%fast` poke: the noun that the gate leaves is the bridge's noun of the model's new state
(track FAST, run one, 2026-12-24)

`Top.pokeArm s pend ovo` (`lemmas/Link/State/PokeArm.lean`) returns the product, the new state of the model and the
new frame slot `pend.jets` (`Jug.pendNext`); the link of the gate `s2/poke/$` asks that the Nock's new core has
`Frame.stNoun` of these at axis 14.  For a `%fast` poke, here is what the model returns, read backwards, and the
noun of the new state written as the Nock builds it:

* **`fastPokeN_some`**: where `Total.fastPokeN` returns, the roll returned registrations `reg'`, and the value is
  that of the branch taken (no reset: the registrations written into `jets`; reset: `coleUpdate` over the bells of
  the code table returned `cole`, and the four caches are emptied iff `call.cole` changed);
* `lrestNoun`, `longNoun_fresh`, `stNoun_parts`: the nouns of `long-ska` and of the state by their parts (all by
  `rfl`: the four fields `root core batt arms` of `Regs.toNoun` are the four of `jetsNoun` at `XN.fresh reg`);
* `cole_test`, `cacheNoun_drop`: the test `!=(cole call.cole..)` of the Hoon (10062 to 10065) on nouns is the
  model's test on `~(tap by)`, and the noun of the emptied cache;
* **`out_false`**, **`out_true`**: where `Top.pokeArm` returns on `[%fast reset p]`, the product is `~` and the
  noun `stNoun r.2.1 r.2.2` of the new state at the new `pend.jets` is the noun the branch builds: the old state
  with `[root core batt arms]` of the roll and `pend.jets` of `+uni-ju` / `+dif-ju` (`Fast.pend_fast`), or the
  product of `+ska-cole-restore` (`Fast.coleRestore_link`) with the cache cleared by the test.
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

/-- The library of the section is the pill's, in this file only (as in `FastMold.lean`). -/
local instance libAtFO : LibAt libP := ⟨⟩

/-! ## What the model returns -/

/-- **A `%fast` branch of the model that returns, read backwards.** -/
theorem fastPokeN_some {st : SX} {rs : Bool} {p : Noun}
    {q : JX FinMap Regs × PokeM.Cache FinMap RawStGenCheck.TM (CRX FinMap)} (h : fastPokeN st rs p = some q) :
    ∃ reg', fastRoll p (fastReg0 st rs) = some reg' ∧
      ((rs = false ∧ q = (⟨XN.fresh reg', st.jets.cole, st.jets.flags⟩, st.cache)) ∨
        (rs = true ∧ ∃ cole : FinMap Bell Noun,
          coleUpdate reg'.core reg'.arms (fun _ _ => false) (allSeeks st.long.code) Treap.empty = some cole ∧
          q = (⟨XN.fresh reg', cole, st.jets.flags⟩,
            if Treap.tap cole = Treap.tap st.jets.cole then st.cache else dropCache st.cache))) := by
  unfold fastPokeN at h
  cases hr : fastRoll p (if rs then ⟨A 0, A 0, A 0, A 0, A 0⟩ else XN.fresh st.jets.reg) with
  | none => rw [hr] at h; cases h
  | some reg =>
    rw [hr] at h
    simp only [Option.bind_some] at h
    refine ⟨reg, hr, ?_⟩
    cases rs with
    | false =>
      simp only [Bool.false_eq_true, if_false, Option.some.injEq] at h
      exact Or.inl ⟨rfl, h.symm⟩
    | true =>
      simp only [if_true] at h
      cases hc : coleUpdate reg.core reg.arms (fun _ _ => false) (allSeeks st.long.code)
          (Treap.empty : FinMap Bell Noun) with
      | none => rw [hc] at h; cases h
      | some cole =>
        rw [hc] at h
        simp only [Option.map_some, Option.some.injEq] at h
        exact Or.inr ⟨rfl, cole, rfl, h.symm⟩

/-! ## The nouns by their parts -/

/-- `long-ska` past `jets`: `[memo code calls vars seek]`.  It reads the flags of the jets state and nothing else
of it. -/
noncomputable def lrestNoun (L : LongB FinMap) (fl : FinMap Bell (Bool × Bool)) : Noun :=
  C (memoNoun L.memo) (C (codeNoun fl L.code)
    (C (FinMap.toNoun (fun e => FinMap.setNoun e.calls) L.code)
      (C (FinMap.toNoun FinMap.setNoun L.vars) (FinMap.toNoun (fun e => e.seek.toNoun) L.code))))

theorem longNoun_parts (L : LongB FinMap) (j : JX FinMap Regs) (pend : Noun) :
    longNoun L j pend = C (jetsNoun j pend) (lrestNoun L j.flags) := rfl

/-- **`long-ska` with the registrations of a roll written in**: the four fields of `Regs.toNoun` are the four of
`jets`; `new.regs` is not in `jets`. -/
theorem longNoun_fresh (L : LongB FinMap) (reg : Regs) (cole : FinMap Bell Noun) (fl : FinMap Bell (Bool × Bool))
    (pend : Noun) :
    longNoun L ⟨XN.fresh reg, cole, fl⟩ pend =
      C (C reg.root (C reg.core (C reg.batt (C reg.arms (C pend
        (C (FinMap.toNoun (fun x => x) cole) (backNoun cole))))))) (lrestNoun L fl) := rfl

/-- The noun of a state by its parts. -/
theorem stNoun_parts (st : SX) (pend : Noun) :
    stNoun st pend = C (A 0) (C (C (C st.jets.reg.root (C st.jets.reg.core (C st.jets.reg.batt (C st.jets.reg.arms
      (C pend (C (FinMap.toNoun (fun x => x) st.jets.cole) (backNoun st.jets.cole)))))))
        (lrestNoun st.long st.jets.flags)) (C (A 0) (cacheNoun st.cache))) := rfl

/-! ## The test of the caches -/

/-- **The Hoon's test `=(cole call.cole..)` on the nouns is the model's test on `~(tap by)`.** -/
theorem cole_test (c c' : FinMap Bell Noun) :
    FinMap.toNoun (fun x => x) c = FinMap.toNoun (fun x => x) c' ↔ Treap.tap c = Treap.tap c' := by
  constructor
  · intro h
    have e : c = c' := toNoun_inj' (fun _ _ e => e) h
    rw [e]
  · intro h
    have e : c = c' := tap_eq_ext h
    rw [e]

/-- **The noun of the cache with `nary`, `mono`, `inl`, `sure` emptied.** -/
theorem cacheNoun_drop (c : PokeM.Cache FinMap RawStGenCheck.TM (CRX FinMap)) :
    cacheNoun (dropCache c) = C (A 0) (C (A 0) (C (FinMap.toNoun FinMap.setNoun c.sccs) (C (A 0) (A 0)))) := by
  have e : ∀ {κ ν : Type} [TKey κ] (f : ν → Noun), FinMap.toNoun f (Treap.empty : FinMap κ ν) = A 0 :=
    fun f => toNoun_of_none (fun _ => rfl)
  simp only [cacheNoun, dropCache, e]

/-! ## The OUT tie -/

/-- `[%fast reset p]` is read as the `%fast` ovum. -/
theorem pokeArm_fast (s : SX) (pend : Noun) (rs : Bool) (p : Noun) :
    pokeArm s pend (C (A Tag.fast) (C (flag rs) p)) =
      (fastPokeN s rs p).map fun q =>
        ((Prod.nil : Prod RawStGenCheck.TM), ({ s with jets := q.1, cache := q.2 } : SX),
          pendNext pend s.jets.reg.core q.1.reg.core (Ovum.fast rs p) (Prod.nil : Prod RawStGenCheck.TM)) := by
  have h := pokeArm_acc (s := s) (pend := pend) (ov := Ovum.fast rs p) trivial
  have e : (Ovum.fast rs p).toNoun = C (A Tag.fast) (C (flag rs) p) := rfl
  rw [e] at h
  rw [h, pokeP_fast]
  cases fastPokeN s rs p <;> rfl

/-- **THE OUT TIE, NO RESET.**  Where the gate's model returns on `[%fast | p]`: the roll returned `reg'`, the
product is `~`, and the noun of the new state at the new `pend.jets` is the old state's noun with `root`, `core`,
`batt`, `arms` of `reg'` and `pend.jets` replaced by `Jug.pendNext` (what `+uni-ju` / `+dif-ju` compute:
`Fast.pend_fast`); `cole`, the rest of `long-ska` and the cache as they were. -/
theorem out_false {s : SX} {pend p : Noun} {r : Prod RawStGenCheck.TM × SX × Noun}
    (h : pokeArm s pend (C (A Tag.fast) (C (flag false) p)) = some r) :
    ∃ reg', fastRoll p (fastReg0 s false) = some reg' ∧ r.1 = Prod.nil ∧
      r.2.2 = pendNext pend s.jets.reg.core reg'.core (Ovum.fast false p) (Prod.nil : Prod RawStGenCheck.TM) ∧
      stNoun r.2.1 r.2.2 = C (A 0) (C (C (C reg'.root (C reg'.core (C reg'.batt (C reg'.arms (C r.2.2
        (C (FinMap.toNoun (fun x => x) s.jets.cole) (backNoun s.jets.cole)))))))
          (lrestNoun s.long s.jets.flags)) (C (A 0) (cacheNoun s.cache))) := by
  rw [pokeArm_fast] at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨reg', hr, hcase⟩ := fastPokeN_some hq
  rcases hcase with ⟨-, rfl⟩ | ⟨e, -⟩
  · exact ⟨reg', hr, rfl, rfl, rfl⟩
  · cases e

/-- **THE OUT TIE, RESET.**  Where the gate's model returns on `[%fast & p]`: the roll returned `reg'` from
`*regs`, `coleUpdate` over the bells of the code table returned `cole`, the product is `~`, the new `pend.jets` is
`~`, and the noun of the new state is the product of `+ska-cole-restore` (`Fast.coleRestore_link`) with the cache
kept where the noun of `call.cole` did not change and emptied (but for `sccs`) where it did. -/
theorem out_true {s : SX} {pend p : Noun} {r : Prod RawStGenCheck.TM × SX × Noun}
    (h : pokeArm s pend (C (A Tag.fast) (C (flag true) p)) = some r) :
    ∃ (reg' : Regs) (cole : FinMap Bell Noun), fastRoll p (fastReg0 s true) = some reg' ∧
      coleUpdate reg'.core reg'.arms (fun _ _ => false) (allSeeks s.long.code) Treap.empty = some cole ∧
      r.1 = Prod.nil ∧ r.2.2 = A 0 ∧
      stNoun r.2.1 r.2.2 = C (A 0) (C (longNoun s.long ⟨XN.fresh reg', cole, s.jets.flags⟩ (A 0)) (C (A 0)
        (if FinMap.toNoun (fun x => x) s.jets.cole = FinMap.toNoun (fun x => x) cole then cacheNoun s.cache
          else C (A 0) (C (A 0) (C (FinMap.toNoun FinMap.setNoun s.cache.sccs) (C (A 0) (A 0))))))) := by
  rw [pokeArm_fast] at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨reg', hr, hcase⟩ := fastPokeN_some hq
  rcases hcase with ⟨e, -⟩ | ⟨-, cole, hc, rfl⟩
  · cases e
  · refine ⟨reg', cole, hr, hc, rfl, rfl, ?_⟩
    by_cases ht : Treap.tap cole = Treap.tap s.jets.cole
    · have hn : FinMap.toNoun (fun x => x) s.jets.cole = FinMap.toNoun (fun x => x) cole :=
        ((cole_test cole s.jets.cole).mpr ht).symm
      rw [if_pos hn]
      simp only [if_pos ht]
      rfl
    · have hn : ¬ FinMap.toNoun (fun x => x) s.jets.cole = FinMap.toNoun (fun x => x) cole :=
        fun e => ht ((cole_test cole s.jets.cole).mp e.symm)
      rw [if_neg hn, ← cacheNoun_drop]
      simp only [if_neg ht]
      rfl

end Fast
end Link
end Formalization

#print axioms Formalization.Link.Fast.fastPokeN_some
#print axioms Formalization.Link.Fast.cole_test
#print axioms Formalization.Link.Fast.cacheNoun_drop
#print axioms Formalization.Link.Fast.out_false
#print axioms Formalization.Link.Fast.out_true
