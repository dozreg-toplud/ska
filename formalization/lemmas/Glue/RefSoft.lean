import lemmas.Glue.LeafStable
import lemmas.Glue.Wire17
import lemmas.Ska.SccLoopSoftTry

/-!
# The soft reference `refS` (track G2, 2026-12-01)

Track I's finding (2026-11-30, `tools/hoon/softopt.hoon`): at an SCC member that makes a soft
call, the real `+compile-scc` puts the pessimistic block (`%csl` / `%jsp`, the tries of
`+soft-emit`) into `nary.cache`.  K's ring model `finishLFCR` has no soft call: `callLR` crashes
where `sof` holds, so `refR D` is `none` at such a member and `CompLeaves16.scc` at `refR` was
FALSE there (and so was `callee`, at every caller of such a member: `refN` of `ref0` is `none`
at it).

* **`softR D`**: I's soft model `finishLFCS2` (`runLCS2`, `+soft-emit` with tries,
  `Ska/SccLoopSoftTry.lean`) of `D.inl` at the bell's cape, under the table's `+sound`; `none`
  at the whole-subject forms.
* **`refS D`**: `refR D` where it answers, `softR D` where it does not.  So `refS` is `refR` at
  every bell whose compile makes no soft call, the soft model at the members that make one.
  The ring is a parameter of the soft model (track I3: `callLS` emits `jumpOpR` / `callOpR` of
  `env.ring b` and gives `+soft-new` that `rin`, `softEmit` emits the ops of `rin`), so `softR`
  answers also at a member that makes a soft call AND calls a callee with a ring, where the real
  compiler emits `%csf` / `%jsf` / `%caf` (`tools/hoon/softring.hoon`; the "ring+soft" gap of
  LEDGER section 10, closed).
* **`SoftLeaves`** (owner I; `contract` also C / J: soft calls are not in the contract class):
  the three facts the assembly needs at a soft-only bell (`refR` none, `softR` some): its
  contract (`contract`), and that it moves across `+ska-poke` (`stable`) and to another jets
  noun at `jets-hot = ~` (`jets`, for `%jets` and `%fast`).  Everywhere else the facts are those
  of `refR` (K's ring leaves, A's theorems).
* `compHypS`: `CompHypOnR` at `refS`; `pokeStateS`: the four leaves across the pokes at `refS`
  from A's theorems and `SoftLeaves`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-- **The n-ary soft model at `D`'s pieces** (`finishLFCS2` of `D.inl` under the table's
`+sound`); no whole-subject form. -/
noncomputable def softR (D : CompData FinMap (TreapMap mugF) Noun Noun) : Ref FinMap (TreapMap mugF) Noun Noun :=
  fun long jets hot b m =>
    if m then none else match b.less with
      | Sock.mk cape _ => (realOf long.code b).bind fun _ => (D.inl long jets hot b).bind fun nm =>
          Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) (D.env long jets hot b false) (snP long) TreapMap.tap nm
            (D.ord long jets hot b) cape (D.bake long jets hot b)
      | _ => none

/-- **The soft reference of `gap17`**: `refR D` where it answers, else `softR D`. -/
noncomputable def refS (D : CompData FinMap (TreapMap mugF) Noun Noun) : Ref FinMap (TreapMap mugF) Noun Noun :=
  fun long jets hot b m =>
    match refR D long jets hot b m with
    | some x => some x
    | none => softR D long jets hot b m

variable {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun}

theorem refS_of_refR {L : LongB FinMap} {j h : Noun} {b : Bell} {m : Bool} {x : Straight (TreapMap mugF)}
    (e : refR D L j h b m = some x) : refS D L j h b m = some x := by
  simp only [refS, e]

theorem refS_cases {L : LongB FinMap} {j h : Noun} {b : Bell} {m : Bool} {x : Straight (TreapMap mugF)}
    (e : refS D L j h b m = some x) :
    refR D L j h b m = some x ∨ (m = false ∧ refR D L j h b m = none ∧ softR D L j h b false = some x) := by
  unfold refS at e
  cases eR : refR D L j h b m with
  | some y => rw [eR] at e; exact Or.inl e
  | none =>
    rw [eR] at e
    cases m with
    | true => simp [softR] at e
    | false => exact Or.inr ⟨rfl, rfl, e⟩

/-- `refS` has `refR`'s whole-subject forms. -/
theorem refS_true (L : LongB FinMap) (j h : Noun) (b : Bell) :
    refS D L j h b true = refDHR CSet D snP L j h b true := by
  unfold refS
  cases e : refR D L j h b true with
  | some y => exact e.symm
  | none => simp only [softR, if_true]; exact e.symm

/-- The needs of `refR` are below those of `refS`. -/
theorem refN_refS_le (L : LongB FinMap) (j h : Noun) : refN Ar (refR D) L j h ≤ refN Ar (refS D) L j h := by
  intro b m x hx
  unfold refN at hx ⊢
  cases e : refR D L j h b m with
  | none => rw [e] at hx; cases hx
  | some y => rw [e] at hx; rw [refS_of_refR e]; exact hx

/-- **The soft leaves (owner I; `contract` also C, J)**: at a bell where `refR` does not answer
and the soft model does (a member whose compile makes a soft call), its contract, and that it
moves across `+ska-poke` and to another jets noun at `jets-hot = ~`. -/
structure SoftLeaves (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) : Prop where
  /-- I, C, J: the contract of the soft code (soft calls are not in the contract class yet). -/
  contract : ∀ long jets hot b s, InvB libP long → Tr14 long jets hot → refR D long jets hot b false = none →
    softR D long jets hot b false = some s →
      BellContract libP (refN Ar (refS D) long jets hot) b false (Ar.optimize s)
  /-- I (G on `D`): the soft code is kept by `+ska-poke`, up to `SameO`. -/
  stable : ∀ (st : PSt) s f r b x, I14 st → Ar.skaPoke s f st.long st.jets st.hot = some r → InvB libP st.long →
    refR D st.long st.jets st.hot b false = none → softR D st.long st.jets st.hot b false = some x →
      ∃ x', refS D r.2.1 r.2.2.1 st.hot b false = some x' ∧ SameO Ar x x'
  /-- I (G on `D`): at `jets-hot = ~` the soft code does not depend on the jets noun, up to
  `SameO` (for `%jets` and `%fast`). -/
  jets : ∀ (L : LongB FinMap) (j j' : Noun) b x, InvK libP L → refR D L j (A 0) b false = none →
    softR D L j (A 0) b false = some x → ∃ x', refS D L j' (A 0) b false = some x' ∧ SameO Ar x x'

/-- **`refS` moves to any jets noun at `jets-hot = ~`**: `refR_jets_moves` and `SoftLeaves.jets`. -/
theorem refS_jets_moves (hB : RingBlindD D) (hO : OptRing Ar) (hL : RingLeaves CSet libP D snP Tr14)
    (hSo : SoftLeaves Ar D) (L : LongB FinMap) (hK : InvK libP L) (j j' : Noun) :
    RefMoves Ar (refS D) L j (A 0) L j' (A 0) := by
  intro b m x hx
  rcases refS_cases hx with e | ⟨rfl, e0, es⟩
  · obtain ⟨x', e', hxx⟩ := refR_jets_moves hB hO hL hK j j' b m x e
    exact ⟨x', refS_of_refR e', hxx⟩
  · exact hSo.jets L j j' b x hK e0 es

/-- **The leaves across the pokes at `refS`**: track A's theorems where `refR` answers, the
soft leaves where it does not. -/
theorem pokeStateS {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hG : ∀ st : PSt, PokeReach (enc flagsOf st) → PGood9 OptTotal st) (hD : StableDR Ar D) (hSF : SndFrame Ar)
    (hB : RingBlindD D) (hO : OptRing Ar) (hL : RingLeaves CSet libP D snP Tr14) (hSo : SoftLeaves Ar D) :
    PokeStateR Ar (refS D) I17 where
  stable := by
    intro st s f r b m x hi hp hI hx
    rcases refS_cases hx with e | ⟨rfl, e0, es⟩
    · obtain ⟨x', e', hxx⟩ := stable16_of hR hD hSF hO hL st s f r b m x hi.1 hp hI e
      exact ⟨x', refS_of_refR e', hxx⟩
    · exact hSo.stable st s f r b x hi.1 hp hI e0 es
  jetRoot := fun st s f r out hi => jetRoot16_of (ref := refS D) hR.jetRoot hG st s f r out hi.1
  jets := fun st p r hi => jets16_of hG hR.jetsPoke (refS_jets_moves hB hO hL hSo) st p r hi.1
  fast := fun st rs p r hi => fast16_of hG (fastSub_of hR.fastPoke) (refS_jets_moves hB hO hL hSo) st rs p r hi.1

/-- **`CompHypOnR` at `refS`**: the state leaves at `refS`, the contract where `refR` answers
by K's `contractR_of` (the contract-side leaves at `ref0` with the needs of `refS`), and
`SoftLeaves.contract` where it does not. -/
theorem compHypS {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} {FM : MonoClassH} {FN : NaryClass} {I : PSt → Prop}
    {Rd : PSt → Bell → Prop} {hz : Bool} (hR : Route14 Ar env jet fold frozen bf)
    (hU : UnaryAtR Ar (refS D) hz) (hDG : DireGood6 Ar) (hC : CompLeaves16 Ar (refS D) D FM FN I Rd)
    (hS : PokeStateR Ar (refS D) I) (hRd : ∀ st b, Rd st b → Rd14 Ar st b ∧ (hz = true → st.hot = A 0))
    (hK : ClassLeavesH CSet libP FM FN) (hSo : SoftLeaves Ar D) : CompHypOnR Ar libP (refS D) I Rd :=
  { toCompStateOnR := compState16 hR hU hDG hC hS hRd
    contract := by
      intro st b m s hrd hI hr
      have hT := (hRd st b hrd).1.1
      rcases refS_cases hr with e | ⟨rfl, e0, es⟩
      · exact contractR_of hC.optRing (ringLeaves CSet libP D snP Tr14) (contractOnH_of (contractLeaves16 hC) hK)
          st.long st.jets st.hot b m s hI hT e
      · exact ⟨hSo.contract st.long st.jets st.hot b s hI hT e0 es, fun h => absurd h Bool.false_ne_true⟩ }

end Glue
end SkaModel
end Formalization
