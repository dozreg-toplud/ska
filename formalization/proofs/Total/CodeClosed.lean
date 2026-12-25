import proofs.Top.Assembly
import proofs.Total.DirePoke
import proofs.Total.DirePes
import proofs.Total.ExecCong

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (CODE-CLOSED) at the call graph, and `%dire` at a called bell

The interpreter runs straights that older pokes returned, across later pokes, and issues `%dire` at the bells of their
call ops, by arguments and by subject.  So a bell that such a straight calls must have code in the state at hand.
This file has what follows from the invariant alone:

* `CodeLe`, **`full_code`**, **`dire_code`**: a `%dire` and a `%fast` poke leave `long` as it is; a `%full` poke keeps
  every entry of `long.code` (the scan's `hold`).  The bell of the `%ir` that a `%dire` or a `%full` poke returns has
  code behind the poke.
* **`creach_code`**, `callB_reach`: every bell that the call graph of the code table reaches from a bell with code has
  code (`CallsIn`); the bells that a nomm of the table calls (`callB`: the direct calls and the `%mean`s) are reached
  in one step (`CallsCover`).
* `StrBells`: the bells of the call ops and of the `%hmp` ops of a straight.  That every such bell of a straight that a
  poke returns is reached in the call graph from its bell is `proofs/Total/StrClosed.lean`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.Pill Formalization.SkaModel Formalization.Hoon Formalization.Compiler
open Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-! ## The code table only grows -/

/-- The table `c'` holds every entry of `c`. -/
def CodeLe (c c' : M Bell (VarEntry M)) : Prop := ∀ b e, Treap.get c b = some e → Treap.get c' b = some e

theorem CodeLe.refl (c : M Bell (VarEntry M)) : CodeLe c c := fun _ _ h => h

/-- The compile step does not write `long`. -/
theorem step_long {A : Arms M TM (JX M R) H (CRX M)} {opt : Straight TM → Option (Straight TM)}
    {st : CSt M TM (JX M R) H (CRX M)} {b : Bell} {m : Bool} {p : Straight TM × CSt M TM (JX M R) H (CRX M)}
    (h : compileStepF A opt st b m = some p) : p.2.long = st.long := by
  unfold compileStepF at h
  obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rfl

/-- **The compile step returns only at a bell with code** (a hit of a cache is excluded by the key clauses, and
the compile reads the code of the bell). -/
theorem step_code {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    {opt : Straight TM → Option (Straight TM)}
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXD (M := M) (H := H) lib RG st) {b : Bell} {m : Bool}
    {p : Straight TM × CSt M TM (JX M R) H (CRX M)} (h : compileStepF A opt st b m = some p) :
    ∃ e, Treap.get st.long.code b = some e := by
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rw [hA.sccOf] at hq
  have hq' : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q := hq
  have hJ := hI.inv.inv
  have hscc : ∀ x, Treap.has q.1 x = true ↔ CReach st.long.code b x ∧ CReach st.long.code x b := by
    cases hg : Treap.get st.cache.sccs b with
    | some s0 =>
      have e : q = (s0, st.cache.sccs) := by
        unfold sccArmF at hq'
        simp only [hg, Option.some.injEq] at hq'
        exact hq'.symm
      subst e
      exact hJ.sccs.cls b s0 hg
    | none => exact (sccArmF_miss hJ.sccs.closed hJ.callsIn hg hq').1
  have hT0 : SccT st.long.code (sccX sccFuelX st.long st.cache.sccs q.1) :=
    sccX_sccT sccFuelX_ok hJ.sccs hJ.callsIn hscc
  have hinl1 : InlInv st.long st.jets ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)).rest.inl :=
    hJ.inl
  cases m with
  | true =>
    simp only [if_true] at hp0
    unfold compiledMono at hp0
    split at hp0
    · rename_i s0 hs0
      exact hI.monoK b s0 hs0
    · obtain ⟨u, hu, -⟩ := Option.map_eq_some_iff.mp hp0
      rw [hA.unary] at hu
      exact (unaryArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu).1
  | false =>
    simp only [Bool.false_eq_true, if_false] at hp0
    unfold compiledNary at hp0
    split at hp0
    · rename_i s0 hs0
      exact hI.naryK b s0 hs0
    · rename_i hmiss
      obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, hs0, -⟩ := Option.map_eq_some_iff.mp hp0
      rw [hA.scc] at hu
      obtain ⟨k1, k2⟩ :=
        sccArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu
      rcases k1 b s0 (k2 b s0 hs0) with ⟨s1, hs1⟩ | hc
      · cases hs1.symm.trans hmiss
      · exact hc

/-- **A `%dire` poke that returns** leaves `long` as it is, returns an `%ir` of its bell, and its bell has code. -/
theorem dire_code {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    {opt : Straight TM → Option (Straight TM)}
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXN (M := M) (H := H) lib RG st) {b : Bell} {m : Bool}
    {out : Prod TM} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF A opt st (Ovum.dire b m) = some (out, st')) :
    st'.long = st.long ∧ (∃ c, out = Prod.ir b c (Noun.atom 0)) ∧ ∃ e, Treap.get st.long.code b = some e := by
  simp only [pokeSF] at hp
  obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
  cases hp2
  exact ⟨step_long hp1, ⟨_, rfl⟩, step_code hA hI.inv hp1⟩

/-- **A `%full` poke that returns** keeps every entry of `long.code`, returns an `%ir`, and the bell of the `%ir`
has code behind the poke. -/
theorem full_code (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {X : RegsX R}
    {RG : R → Prop} {opt : Straight TM → Option (Straight TM)}
    {st : CSt M TM (JX M R) H (CRX M)} {s f : Noun} (hI : InvXN (M := M) (H := H) lib RG st)
    {out : Prod TM} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF (armsXC A0 env jet fold frozen X) opt st (Ovum.full s f) = some (out, st')) :
    CodeLe st.long.code st'.long.code ∧
      ∃ rb c new, out = Prod.ir rb c new ∧ ∃ e, Treap.get st'.long.code rb = some e := by
  simp only [pokeSF] at hp
  obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
  have hk' : scanArmX env jet fold frozen (anaFuel env (regX X)) bakeFuel X s f st.long st.jets st.hot
      = some r := hk
  have hJ := hI.inv.inv.inv
  obtain ⟨-, -, -, -, ⟨nb, hnb⟩, hold, -, -⟩ :=
    scanArmX_keeps hJ.scan.invB hJ.cover hJ.callsIn hJ.flags hk'
  have hrb : ∃ e, Treap.get r.2.1.code r.1 = some e := by
    unfold realOf at hnb
    cases hg : Treap.get r.2.1.code r.1 with
    | none => rw [hg] at hnb; cases hnb
    | some e => exact ⟨e, rfl⟩
  split at hp
  · cases hp
    exact ⟨hold, _, _, _, rfl, hrb⟩
  · obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    have hl := step_long hp1
    refine ⟨?_, _, _, _, rfl, ?_⟩
    · show CodeLe st.long.code p.2.long.code
      rw [hl]
      exact hold
    · show ∃ e, Treap.get p.2.long.code r.1 = some e
      rw [hl]
      exact hrb

/-! ## The call graph is closed in the code table -/

/-- **Every bell that the call graph reaches from a bell with code has code.** -/
theorem creach_code {code : M Bell (VarEntry M)} (hin : CallsIn code) {b k : Bell} (h : CReach code b k)
    (hb : ∃ e, Treap.get code b = some e) : ∃ e, Treap.get code k = some e := by
  induction h with
  | refl => exact hb
  | step hc _ ih =>
    obtain ⟨e, he, hh⟩ := hc
    exact ih (hin _ e _ he hh)

/-- **The bells that the nomm of a bell calls are reached from it** (the direct calls and the `%mean`s). -/
theorem callB_reach {code : M Bell (VarEntry M)} (hcov : CallsCover code) {b : Bell} {e : VarEntry M}
    (he : Treap.get code b = some e) {k : Bell} (hk : k ∈ callB e.nomm) : CReach code b k :=
  CReach.step ⟨e, he, hcov b e he k hk⟩ (CReach.refl k)

/-- The call graph of a larger table reaches what that of a smaller one reaches. -/
theorem creach_le {c c' : M Bell (VarEntry M)} (hle : CodeLe c c') {b k : Bell} (h : CReach c b k) :
    CReach c' b k := by
  induction h with
  | refl => exact CReach.refl _
  | step hc _ ih =>
    obtain ⟨e, he, hh⟩ := hc
    exact CReach.step ⟨e, hle _ e he, hh⟩ ih

/-! ## The bells of the ops of a straight (`StrClosed.lean` proves them closed in the code table) -/

/-- The bell of an op that pushes a `%meaf` frame (`+eval-mook` calls it by arguments). -/
def poleMeaf : Pole → Option Bell
  | Pole.hmp a _ _ => some a
  | _ => Option.none

/-- Every bell of a call op, of a call end and of a `%hmp` op of the straight is in `C`. -/
def StrBells (C : Bell → Prop) (s : Straight TM) : Prop :=
  ∀ k b, HoonMap.get s.blocks k = some b →
    (∀ p ∈ b.body, (∀ c, poleCall p = some c → C c.1) ∧ ∀ a, poleMeaf p = some a → C a) ∧
      ∀ c, finCall b.fin = some c → C c.1

end Formalization.SkaModel.Total
