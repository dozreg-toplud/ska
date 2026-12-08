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

## The pessimized finish (track I6, 2026-12-01)

Track I5's finding (`tools/hoon/pessfinal.py`, `pessreal.hoon`): on the final (`%done`) pass
`member` of `+compile-scc-in` puts ``(finish `need-pessimized)`` when the kept join of the
compile's need with the entry's is not the compile's: the entry of `nary.cache` then has the
PESSIMIZED need and ends in the code of `+coerce-soft` (8 of the 839 n-ary functions of `ream`).
A reference with `(finish ~)` there made `CompLeaves16.scc` and `callee` false (the callers read
the pessimized need).  So:

* `D.pes` (`CompData.pes`): the pessimized need of the final pass of a bell, or none;
* `softR D` ends at `D.pes` (`Comp.finPes`: `+coerce-soft` of `Ska/CoerceSoft.lean`, checked
  against the compiler in `Ska/SccLoopPessCheck.lean`);
* `refS D` is `softR D` at every n-ary form with a `D.pes` (`SoftAt`: the soft model answers
  where `refR` does not or the final pass pessimizes), so `refN Ar (refS D)` has the pessimized
  needs, which `CalleeNeeds` asks the callers to have read;
* `refR D` is unchanged (`(finish ~)`); it is not read at a pessimized n-ary form.  `PiecesEq`
  has `pes`, so `RingBlindD` and `StableDR` keep `D.pes` across the jets nouns and the pokes;
* **`SoftLeaves.pess`**: the ONE new leaf, the contract of the code that ends in `+coerce-soft`
  (the tries on the entry registers and the fall to the bell's own subject version, `%jsp`).
  `stable` and `jets` are asked at `SoftAt`.

## Hinted n-ary members (track I8, 2026-12-01; finding F3 of track I7)

The n-ary models had no hint case: `refR`, `softR`, `refS` were `none` at an SCC member whose
`+inlined` nomm holds a hint, where the compiler returns a straight (`CompLeaves16.scc` and
`callee` FALSE there).  Now:

* `softR D` (the run `Comp.runLCS2`) has the hint cases of `+run` (`%11` static and dynamic,
  `%12`, the constant `%mean`; the text of `runLCHR` at `mono` `|`, `tools/gen/runlch.py`), checked
  against the compiler block for block at `%fast`, `%spot`, `%mean`, `%12` members
  (`Ska/SccLoopPessCheck.lean`, `Ska/SccLoopHintCheck.lean`);
* `refR D` is UNCHANGED: K's ring model `finishLFCR` on `runLCMR env false`, `none` at a hint.
  So `refS D` is `softR D` at every hinted n-ary member (`SoftAt` holds there by its first
  disjunct), and nothing of A's and K's theorems on `refR` is touched.  The other choice, the
  hinted run `runLCHR env snd false` inside `finishLFCR`, also moves the no-ring reference
  `finishLFC` and the n-ary class chain of `ContractLeavesOnH` (about forty files of other
  tracks) for the same leaves: the contract of hinted n-ary code has no class either way;
* **`SoftLeaves.hinted`**: the ONE new leaf, the contract of the code of a hinted n-ary member
  (pessimized or not).  `contract` and `pess` are asked at hint-free nomms only, so the three
  contract leaves are disjoint.  `stable` and `jets` are asked at `SoftAt`, hence at the hinted
  members too;
* NOT covered, the residue of F3: the DEFERRED `%mean` (the nomm `%mean` with no constant from
  `+mean-konst`; `%hmp` / `%hme` on the need of the trap's arm, `+soft-new` of kind `%mean`,
  the `%mean` branch of `+soft-emit`) is modelled by no run, at either `mono`: `softR` is `none`
  at a member that holds one (exact input: case `hm3` of `sccreal.py --hint`, a `~_` whose trap
  reads the sample), and `SccFinal.nary` is false there.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-- **The n-ary soft model at `D`'s pieces** (`finishLFCS2` of `D.inl` under the table's
`+sound`, ending at `D.pes`: `(finish ~)`, or `+coerce-soft` at the pessimized need of the final
pass); no whole-subject form.  Since track I8 its run `Comp.runLCS2` has the hint cases of
`+run`, so it answers at a hinted nomm too (not at a deferred `%mean`). -/
noncomputable def softR (D : CompData FinMap (TreapMap mugF) Noun Noun) : Ref FinMap (TreapMap mugF) Noun Noun :=
  fun long jets hot b m =>
    if m then none else match b.less with
      | Sock.mk cape _ => (realOf long.code b).bind fun _ => (D.inl long jets hot b).bind fun nm =>
          Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) (D.env long jets hot b false) (snP long) TreapMap.tap nm
            (D.ord long jets hot b) cape (D.bake long jets hot b) ((D.pes long jets hot b).map fun np => (b, np))
      | _ => none

/-- **The soft reference of `gap17`**: `softR D` at an n-ary form whose final pass pessimizes;
elsewhere `refR D` where it answers, else `softR D`. -/
noncomputable def refS (D : CompData FinMap (TreapMap mugF) Noun Noun) : Ref FinMap (TreapMap mugF) Noun Noun :=
  fun long jets hot b m =>
    if m = false ∧ D.pes long jets hot b ≠ none then softR D long jets hot b m else
    match refR D long jets hot b m with
    | some x => some x
    | none => softR D long jets hot b m

/-- **Where the n-ary form is the soft model's**: `refR` does not answer (a soft call, or a
hint in the nomm: `refR` is the hint-free ring model), or the final pass pessimizes. -/
def SoftAt (D : CompData FinMap (TreapMap mugF) Noun Noun) (L : LongB FinMap) (j h : Noun) (b : Bell) : Prop :=
  refR D L j h b false = none ∨ D.pes L j h b ≠ none

variable {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun}

theorem refS_of_refR {L : LongB FinMap} {j h : Noun} {b : Bell} {m : Bool} {x : Straight (TreapMap mugF)}
    (hp : m = true ∨ D.pes L j h b = none) (e : refR D L j h b m = some x) : refS D L j h b m = some x := by
  have hn : ¬ (m = false ∧ D.pes L j h b ≠ none) := by
    rintro ⟨rfl, h1⟩
    rcases hp with h0 | h0
    · cases h0
    · exact h1 h0
  simp only [refS, if_neg hn, e]

/-- At a pessimized n-ary form `refS` is the soft model. -/
theorem refS_pes {L : LongB FinMap} {j h : Noun} {b : Bell} (hp : D.pes L j h b ≠ none) :
    refS D L j h b false = softR D L j h b false := by
  unfold refS
  rw [if_pos ⟨rfl, hp⟩]

theorem refS_cases {L : LongB FinMap} {j h : Noun} {b : Bell} {m : Bool} {x : Straight (TreapMap mugF)}
    (e : refS D L j h b m = some x) :
    (refR D L j h b m = some x ∧ (m = true ∨ D.pes L j h b = none)) ∨
      (m = false ∧ SoftAt D L j h b ∧ softR D L j h b false = some x) := by
  unfold refS at e
  by_cases hc : m = false ∧ D.pes L j h b ≠ none
  · obtain ⟨rfl, hp⟩ := hc
    rw [if_pos ⟨rfl, hp⟩] at e
    exact Or.inr ⟨rfl, Or.inr hp, e⟩
  · rw [if_neg hc] at e
    have hp : m = true ∨ D.pes L j h b = none := by
      cases m with
      | true => exact Or.inl rfl
      | false => exact Or.inr (Classical.byContradiction fun h0 => hc ⟨rfl, h0⟩)
    cases eR : refR D L j h b m with
    | some y => rw [eR] at e; exact Or.inl ⟨e, hp⟩
    | none =>
      rw [eR] at e
      cases m with
      | true => simp [softR] at e
      | false => exact Or.inr ⟨rfl, Or.inl eR, e⟩

/-- **At a pessimized n-ary form the straight of the soft model has the pessimized need**
(`Comp.finishLFCS2_pes_need`: `+coerce-soft` returns a need of the pessimized shape). -/
theorem softR_pes_need {L : LongB FinMap} {j h : Noun} {b : Bell} {np : NeedOrd} {s : Straight (TreapMap mugF)}
    (hp : D.pes L j h b = some np) (hs : softR D L j h b false = some s) : s.need = np := by
  simp only [softR, Bool.false_eq_true, if_false, hp, Option.map_some] at hs
  split at hs
  · obtain ⟨_, -, hs⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨nm, -, hs⟩ := Option.bind_eq_some_iff.1 hs
    exact Comp.finishLFCS2_pes_need hs
  · cases hs

/-- The soft model answers at the nomm of `+inlined` only. -/
theorem softR_inl {L : LongB FinMap} {j h : Noun} {b : Bell} {s : Straight (TreapMap mugF)}
    (hs : softR D L j h b false = some s) : ∃ nm, D.inl L j h b = some nm := by
  simp only [softR, Bool.false_eq_true, if_false] at hs
  split at hs
  · obtain ⟨_, -, hs⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨nm, hn, -⟩ := Option.bind_eq_some_iff.1 hs
    exact ⟨nm, hn⟩
  · cases hs

/-- **The need of the reference at a pessimized n-ary form is the pessimized need**: what the
callers of the member read (`CalleeNeeds` at `refN Ar (refS D)`, through `+optimize`, which
keeps the need). -/
theorem refS_pes_need {L : LongB FinMap} {j h : Noun} {b : Bell} {np : NeedOrd} {s : Straight (TreapMap mugF)}
    (hp : D.pes L j h b = some np) (hs : refS D L j h b false = some s) : s.need = np :=
  softR_pes_need hp ((refS_pes (by rw [hp]; exact Option.some_ne_none np)).symm.trans hs)

/-- `refS` has `refR`'s whole-subject forms. -/
theorem refS_true (L : LongB FinMap) (j h : Noun) (b : Bell) :
    refS D L j h b true = refDHR CSet D snP L j h b true := by
  unfold refS
  rw [if_neg (fun hc => Bool.noConfusion hc.1)]
  cases e : refR D L j h b true with
  | some y => exact e.symm
  | none => simp only [softR, if_true]; exact e.symm

/-- The needs of `refR` are below those of `refS`, where no final pass pessimizes (at a
pessimized form the need of `refS` is the pessimized one, not `refR`'s). -/
theorem refN_refS_le (L : LongB FinMap) (j h : Noun) (hp : ∀ b, D.pes L j h b = none) :
    refN Ar (refR D) L j h ≤ refN Ar (refS D) L j h := by
  intro b m x hx
  unfold refN at hx ⊢
  cases e : refR D L j h b m with
  | none => rw [e] at hx; cases hx
  | some y => rw [e] at hx; rw [refS_of_refR (Or.inr (hp b)) e]; exact hx

/-- **The soft leaves (owner I; `contract`, `pess`, `hinted` also C, J)**: at a bell where the
n-ary form is the soft model's (`SoftAt`: `refR` does not answer, a member whose compile makes a
soft call or whose nomm holds a hint; or the final pass pessimizes), its contract (`hinted` when
the nomm of `+inlined` holds a hint; else `contract` without a pessimized need, `pess` with
one), and that it moves across `+ska-poke` and to another jets noun at `jets-hot = ~`.
ASKED WHERE THE ASSEMBLY USES THEM (G6, 2026-12-01): the contracts at the tables, jets nouns
and `jets-hot` in `Tr` (in `gap17`: `TrOf (Rd17 Ar)`, where the compile step runs), the moves
from the states in `I` (in `gap17`: `I17`, the reached states).  Until then: every `InvK` table,
any jets noun, any `jets-hot`. -/
structure SoftLeaves (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) (I : PSt → Prop)
    (Tr : LongB FinMap → Noun → Noun → Prop) : Prop where
  /-- I, C, J: the contract of the soft code of a hint-free nomm (soft calls are not in the
  contract class yet). -/
  contract : ∀ long jets hot b nm s, InvB libP long → Tr long jets hot → refR D long jets hot b false = none →
    D.pes long jets hot b = none → D.inl long jets hot b = some nm → nm.noHint = true →
    softR D long jets hot b false = some s →
      BellContract libP (refN Ar (refS D) long jets hot) b false (Ar.optimize s)
  /-- I, C, J (track I6): the contract of the code of a hint-free nomm finished with a pessimized
  need, which ends in `+coerce-soft` (`Comp.coerceSoftM`: tries on the entry registers, and the
  bell's own subject version where one is not a cell).  No model of its run and no class has it
  yet.  `BellContractAt` (track S6): the fall calls the bell by subject at the fuel of the whole
  run, so `BellContract` is false here where a subject of the bell fails a try (tracks S4, S5). -/
  pess : ∀ long jets hot b np nm s, InvB libP long → Tr long jets hot → D.pes long jets hot b = some np →
    D.inl long jets hot b = some nm → nm.noHint = true → softR D long jets hot b false = some s →
      BellContractAt libP (refN Ar (refS D) long jets hot) b false (Ar.optimize s)
  /-- I, C, J (NEW, track I8; finding F3): THE contract of the n-ary code of a HINTED nomm (the
  nomm of `+inlined` holds a `%11`, a `%12` or a constant `%mean`), pessimized or not.  The n-ary
  contract class (`NaryClass`, `InFragOnH.inFragN`) has no hinted nomm, and neither has the class
  of the soft calls: no class covers this code.  The whole-subject side has the hinted class
  (`MonoClassH`); its n-ary twin is this leaf.  `BellContractAt` (track S6), as `pess`. -/
  hinted : ∀ long jets hot b nm s, InvB libP long → Tr long jets hot → D.inl long jets hot b = some nm →
    nm.noHint = false → softR D long jets hot b false = some s →
      BellContractAt libP (refN Ar (refS D) long jets hot) b false (Ar.optimize s)
  /-- I (G on `D`): the soft code is kept by `+ska-poke`, up to `SameO`. -/
  stable : ∀ (st : PSt) s f r b x, I st → Ar.skaPoke s f st.long st.jets st.hot = some r → InvB libP st.long →
    SoftAt D st.long st.jets st.hot b → softR D st.long st.jets st.hot b false = some x →
      ∃ x', refS D r.2.1 r.2.2.1 st.hot b false = some x' ∧ SameO Ar x x'
  /-- I (G on `D`): at `jets-hot = ~` the soft code of a state in `I` does not depend on the jets
  noun, up to `SameO`, ASKED AT THE JETS NOUN AFTER A `%fast` POKE of the state (N10, 2026-12-04;
  until then at every noun `j'`).  The one consumer is `fast16_of`; the field `jets` of
  `CompStateOnR` (the `%jets` poke) is vacuous, its premise `¬ JetsOvum (Ovum.jets p)` is false. -/
  jets : ∀ (st : PSt) rs p r b x, I st → st.hot = A 0 → Ar.fastPoke st rs p = some r →
    SoftAt D st.long st.jets (A 0) b →
    softR D st.long st.jets (A 0) b false = some x → ∃ x', refS D st.long r.1 (A 0) b false = some x' ∧ SameO Ar x x'

variable {I : PSt → Prop} {Tr : LongB FinMap → Noun → Noun → Prop}

/-- **`refS` of a state in `I` moves to the jets noun after a `%fast` poke, at `jets-hot = ~`**:
`refR_jets_moves` (any jets noun) and `SoftLeaves.jets` (N10: the jets noun of the poke). -/
theorem refS_jets_moves (hB : RingBlindD D) (hop : Ar.optimize = optimizeP) (hSo : SoftLeaves Ar D I Tr) {st : PSt}
    (hi : I st)
    (hh : st.hot = A 0) (hK : InvK libP st.long) {rs : Bool} {p : Noun} {r : Noun × Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hf : Ar.fastPoke st rs p = some r)
    (h0 : ∀ b m s0, ref0 D st.long st.jets (A 0) b m = some s0 → NoLti s0.blocks ∧ OptTotal s0) :
    RefMoves Ar (refS D) st.long st.jets (A 0) st.long r.1 (A 0) := by
  intro b m x hx
  rcases refS_cases hx with ⟨e, hp⟩ | ⟨rfl, e0, es⟩
  · obtain ⟨x', e', hxx⟩ := refR_jets_moves hB hop hK st.jets r.1 h0 b m x e
    obtain ⟨nb, hnb⟩ := refR_realOf e
    exact ⟨x', refS_of_refR (hp.imp id fun h0 => (hB st.long st.jets r.1 b nb hK hnb).pes ▸ h0) e', hxx⟩
  · exact hSo.jets st rs p r b x hi hh hf e0 es

/-- **The leaves across the pokes at `refS`**: track A's theorems where `refR` answers, the
soft leaves where it does not. -/
theorem pokeStateS {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hG : ∀ st : PSt, PokeReach (enc flagsOf st) → PGood9 OptTotal st) (hD : StableDR Ar D) (hSF : SndFrame Ar D.inl)
    (hB : RingBlindD D)
    (hT0 : ∀ (st : PSt) b m s0, I17 st → ref0 D st.long st.jets st.hot b m = some s0 → NoLti s0.blocks ∧ OptTotal s0)
    (hSo : SoftLeaves Ar D I17 Tr) :
    PokeStateR Ar (refS D) I17 where
  stable := by
    intro st s f r b m x hi hp hI hx
    rcases refS_cases hx with ⟨e, hpe⟩ | ⟨rfl, e0, es⟩
    · obtain ⟨x', e', hxx⟩ := stable16_of hR hD hSF st s f r b m x hi.1 hp hI (fun s0 => hT0 st b m s0 hi) e
      obtain ⟨nb, hnb⟩ := refR_realOf e
      exact ⟨x', refS_of_refR (hpe.imp id fun h0 => (hD st s f r b nb hi.1 hp hnb).pes ▸ h0) e', hxx⟩
    · exact hSo.stable st s f r b x hi hp hI e0 es
  jetRoot := fun st s f r out hi => jetRoot16_of (ref := refS D) hR.jetRoot hG st s f r out hi.1
  jets := fun st p r hi hn => absurd (show JetsOvum (Ovum.jets p) from trivial) hn
  fast := fun st rs p r hi => fast16_of hG (fastSub_of hR.fastPoke)
    (fun st' hi' rs' p' r' hf =>
      refS_jets_moves hB hR.optimize hSo (st := st') ⟨hi', hG st' hi'.1⟩ (hG st' hi'.1).hot hi'.2 hf
        (fun b m s0 e0 => hT0 st' b m s0 ⟨hi', hG st' hi'.1⟩ (by rw [(hG st' hi'.1).hot]; exact e0))) st rs p r hi.1

/-- **`CompHypOnR` at `refS`**: the state leaves at `refS`, the contract where `refR` answers
and the final pass does not pessimize by K's `contractR_of` (the contract-side leaves at `ref0`
with the needs of `refS`); at a soft form `SoftLeaves.hinted` where the nomm of `+inlined` holds
a hint, else `SoftLeaves.pess` where it pessimizes and `SoftLeaves.contract` at the others. -/
theorem compHypS {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} {FM : MonoClassH} {FN : NaryClass} {I : PSt → Prop}
    {Rd : PSt → Bell → Prop} {I' : PSt → Prop} {hz : Bool} (hR : Route14 Ar env jet fold frozen bf)
    (hU : UnaryAtR Ar (refS D) hz) (hDG : DireGood6 Ar) (hC : CompLeaves16 Ar (refS D) D FM FN I Rd Tr)
    (hA : AnswersOn Ar (refS D) Rd) (hS : PokeStateR Ar (refS D) I) (hRd : ∀ st b, Rd st b → Rd14 Ar st b ∧ (hz = true → st.hot = A 0))
    (hTK : ∀ long jets hot, Tr long jets hot → InvK libP long) (hRT : ∀ st b, Rd st b → Tr st.long st.jets st.hot)
    (hK : ClassLeavesH CSet libP FM FN) (hSo : SoftLeaves Ar D I' Tr) : CompHypOnR Ar libP (refS D) I Rd :=
  { toCompStateOnR := compState16 hR hU hDG hC hA hS hRd
    contract := by
      intro st b m s hrd hI hr
      have hT := hRT st b hrd
      rcases refS_cases hr with ⟨e, -⟩ | ⟨rfl, e0, es⟩
      · exact contractR_of hR.optimize (ringLeaves CSet libP D snP Tr)
          (refTotal_on (contractLeaves16 hTK hC).toRefSideMOnH hK.totalMono hK.totalNary)
          (contractOnH_of (contractLeaves16 hTK hC) hK)
          st.long st.jets st.hot b m s hI hT e
      · refine ⟨?_, fun h => absurd h Bool.false_ne_true⟩
        obtain ⟨nm, hnm⟩ := softR_inl es
        cases hh : nm.noHint with
        | false => exact hSo.hinted st.long st.jets st.hot b nm s hI hT hnm hh es
        | true =>
          cases hpe : D.pes st.long st.jets st.hot b with
          | some np => exact hSo.pess st.long st.jets st.hot b np nm s hI hT hpe hnm hh es
          | none =>
            rcases e0 with e0 | e0
            · exact (hSo.contract st.long st.jets st.hot b nm s hI hT e0 hpe hnm hh es).mono (Nat.zero_le _)
            · exact absurd hpe e0 }

end Glue
end SkaModel
end Formalization
