import lemmas.Total.PokeFuelX
import lemmas.Total.OptPassesTot

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The Hoon's `+optimize` in the poke of the instance (track TOT, run eighteen, 1 c)

`fullAnswers_fuelX` (run sixteen) carried (OPT-IN) as the premise `OptInAll`: a statement about the passes (they
were a parameter), the driver level of `+optimize` and the compile at once.  Here the passes are the Hoon's
(`passesH`), their part is proved (`optIn_H`, `OptPassesTot.lean`), and what is left is ONE statement about the
straight the compile gives:

* **`OptOK s`**: the input invariant of `+optimize` (`StInv`, `TotInv`, `ReadsLoop`) of a straight;
* **`OptInvX`** ((OPT-INV), OPEN, OURS): the straight `+compile-unary` of the instance returns has `OptOK`, on a
  state with exactly the facts under which it is proved to return (`unaryArmX_spec`).  NOT proved: nothing on this
  head states the single-assignment facts of the compile at mono `&`;
* **`InvXO`**: `InvX` and `OptOK` of every entry of `mono.cache` (a `%full` poke hands `+optimize` either a fresh
  compile or an entry of `mono.cache`, Hoon `+compiled-mono`);
* **`optInAllX`**: `OptInAll` at `passesH` over `InvXO`, under (OPT-INV);
* **`fullAnswersXO`**: every `%full` poke of the model with the fuelled `+optimize` at the Hoon's passes returns
  from every state with `InvXO`;
* **`fullKeepsXO`**: such a poke keeps `InvXO`; **`invXO_empty`**: the empty state has it.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt

/-- **The input invariant of `+optimize`** of a straight: a rank and a list of labels with `StInv`, `TotInv` and
`ReadsLoop` at the Hoon's pick; plain `ReadsIn`, from which `ReadsLoop` was made (kept for track OPT's static
`EntryOK`, run twenty-five); and `n-args` is `+count-args` of the need (asked by track OPT for `CacheOpt`, run
twenty-five: `+to-straight` computes it so; of a code by subject the need is `%this` and `n-args` is 1). -/
def OptOK (s : Straight TM) : Prop :=
  ∃ (ρ : Nat → Nat) (L : List Nat), StInv ρ L s.blocks ∧ TotOpt.Opt.DInvR s.blocks (fun _ => True) ∧
    ReadsLoop (fun l => l.headD 0) s.nargs s.blocks ∧ ReadsIn s.nargs s.blocks ∧
    Comp.countArgs s.need = some s.nargs

/-- Plain `ReadsIn` of a straight with the input invariant. -/
theorem OptOK.readsIn {s : Straight TM} (h : OptOK s) : ReadsIn s.nargs s.blocks := by
  obtain ⟨_, _, _, _, _, hR, _⟩ := h
  exact hR

/-- `n-args` of a straight with the input invariant is `+count-args` of its need. -/
theorem OptOK.count {s : Straight TM} (h : OptOK s) : Comp.countArgs s.need = some s.nargs := by
  obtain ⟨_, _, _, _, _, _, hC⟩ := h
  exact hC

/-- `OptOK` from plain `ReadsIn` (the form the rows check). -/
theorem optOK_of_reads {s : Straight TM} {ρ : Nat → Nat} {L : List Nat} (hI : StInv ρ L s.blocks)
    (hJ : TotOpt.Opt.DInvR s.blocks (fun _ => True)) (hR : ReadsIn s.nargs s.blocks)
    (hC : Comp.countArgs s.need = some s.nargs) : OptOK s :=
  ⟨ρ, L, hI, hJ, readsLoop_of_reads hI hJ hR, hR, hC⟩

/-- **(OPT-IN) of a straight with the input invariant**, at the Hoon's passes. -/
theorem optIn_of_ok {s : Straight TM} (h : OptOK s) : OptIn passesH s := by
  obtain ⟨ρ, L, hI, hJ, hR, -⟩ := h
  exact optIn_H hI hJ hR

/-- The fuelled `+optimize` at the Hoon's passes returns on a straight with the input invariant. -/
theorem optArmH_ret {s : Straight TM} (h : OptOK s) : ∃ s', optArm passesH s = some s' :=
  optArm_ret (optIn_of_ok h)

section
variable {M : Type → Type → Type} [Treap M] {Map : Type → Type} [HoonMap Map] {J H CR : Type}

omit [HoonMap Map] in
/-- The state a fuelled compile step leaves is the one the total step leaves. -/
theorem compileStepF_state (A : Arms M Map J H CR) (opt : Straight Map → Option (Straight Map))
    (st : CSt M Map J H CR) (b : Bell) (mono : Bool) {p : Straight Map × CSt M Map J H CR}
    (h : compileStepF A opt st b mono = some p) : ∃ p', compileStep A st b mono = some p' ∧ p'.2 = p.2 := by
  unfold compileStepF at h
  unfold compileStep
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rw [hq]
  simp only [Option.bind_some]
  rw [hp0]
  exact ⟨_, rfl, rfl⟩

omit [HoonMap Map] in
/-- **The state a fuelled `%full` poke leaves is the one `pokeS` leaves.** -/
theorem pokeSF_state (A : Arms M Map J H CR) (opt : Straight Map → Option (Straight Map))
    {st st' : CSt M Map J H CR} {s f : Noun} {out : Prod Map}
    (h : pokeSF A opt st (Ovum.full s f) = some (out, st')) :
    ∃ out', pokeS A st (Ovum.full s f) = some (out', st') := by
  simp only [pokeSF] at h
  obtain ⟨r, hk, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [pokeS, hk, Option.bind_some]
  cases hj : A.jetRoot r.2.2.1 st.hot r.1 with
  | some o =>
    simp only [hj] at h
    cases h
    exact ⟨_, rfl⟩
  | none =>
    simp only [hj] at h
    obtain ⟨p, hp, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    obtain ⟨p', hp', e⟩ := compileStepF_state A opt _ r.1 true hp
    rw [hp']
    exact ⟨_, by rw [← e]; rfl⟩

end

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **(OPT-INV)** (OPEN, OURS): the straight `+compile-unary` of the instance returns has the input invariant of
`+optimize`, on a state with the facts under which the compile is proved to return (`unaryArmX_spec`). -/
def OptInvX (M : Type → Type → Type) [Treap M] (R : Type) (lib : Lib) : Prop :=
  ∀ (L : LongB M) (j : JX M R) (c : PokeM.Cache M TM (CRX M)) (scc : M Bell Unit) (func : Bell) (nm : Nomm),
    InvB lib L → CallsCover L.code → CallsIn L.code → FlagsOK L.code j.flags → realOf L.code func = some nm →
    SccsOK L.code c.sccs → (∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func) →
    InlInv L j c.rest.inl → NaryOK (Treap.tap c.nary) →
    RunSpec.Drv.CacheOK ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ →
    ∀ u, unaryRunX sccFuelX L j c.sccs scc c.rest.inl func ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩
        (unaFuelX (R := R) sccFuelX func scc L j c) = some u → OptOK u.1

/-- **The invariant with the clause of `mono.cache`**: `InvX`, and every straight of `mono.cache` has the input
invariant of `+optimize`. -/
structure InvXO (lib : Lib) (RG : R → Prop) (st : CSt M TM (JX M R) H (CRX M)) : Prop where
  inv : InvX lib RG st
  mono : ∀ b s, Treap.get st.cache.mono b = some s → OptOK s

/-- **`InvXO` holds of the empty state**, with registrations in `RG`. -/
theorem invXO_empty (lib : Lib) {RG : R → Prop} {reg : R} (hR : RG reg) (hot : H) :
    InvXO lib RG (⟨⟨Treap.empty, Treap.empty, Treap.empty⟩, ⟨reg, Treap.empty, Treap.empty⟩, hot,
      ⟨Treap.empty, Treap.empty, Treap.empty, ⟨Treap.empty, Treap.empty⟩⟩⟩ : CSt M TM (JX M R) H (CRX M)) where
  inv := invX_empty lib hR hot
  mono := fun b s h => by simp [Treap.get_empty] at h

/-- **What `+compiled-mono` gives at the root of a `%full` poke**, under (OPT-INV): a straight with the input
invariant of `+optimize`, and a `mono.cache` whose every entry has it. -/
theorem rootMonoX (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {X : RegsX R}
    {RG : R → Prop} (ho : OptInvX M R lib) {st : CSt M TM (JX M R) H (CRX M)}
    (hI : InvXO (M := M) (H := H) lib RG st) {s f : Noun} {r : Bell × LongB M × JX M R × Noun}
    (hk : (armsXC A0 env jet fold frozen X).skaPoke s f st.long st.jets st.hot = some r)
    {q : M Bell Unit × M Bell (M Bell Unit)}
    (hq : (armsXC A0 env jet fold frozen X).sccOf r.1 r.2.1 st.cache.sccs = some q)
    {p : Straight TM × PokeM.Cache M TM (CRX M)}
    (hp : compiledMono (armsXC A0 env jet fold frozen X)
      { long := r.2.1, jets := r.2.2.1, hot := st.hot, cache := { st.cache with sccs := q.2 } } r.1 q.1 = some p) :
    OptOK p.1 ∧ ∀ b s, Treap.get p.2.mono b = some s → OptOK s := by
  have hk' : scanArmX env jet fold frozen (anaFuel env (regX X)) bakeFuel X s f st.long st.jets st.hot
      = some r := hk
  obtain ⟨hB, hcov, hin, hfl, ⟨nb, hnb⟩, hold, -, -⟩ :=
    scanArmX_keeps hI.inv.scan.invB hI.inv.cover hI.inv.callsIn hI.inv.flags hk'
  have hS := sccsOK_scan hI.inv.sccs hold
  have hinl : InlInv r.2.1 r.2.2.1 st.cache.rest.inl :=
    inlInv_scan hI.inv.scan.invB hI.inv.callsIn hB hcov hold hI.inv.inl
  have hq' : sccArmF (sccFuelX r.1 r.2.1 st.cache.sccs) r.1 r.2.1 st.cache.sccs = some q := hq
  have hbc : ∃ e, Treap.get r.2.1.code r.1 = some e := by
    obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hnb
    exact ⟨e, he⟩
  obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hS hin hbc hq'
  unfold compiledMono at hp
  split at hp
  · rename_i s0 hs0
    cases hp
    exact ⟨hI.mono _ _ hs0, hI.mono⟩
  · obtain ⟨u, hu, hp⟩ := Option.map_eq_some_iff.mp hp
    cases hp
    have hu2 : unaryArmX sccFuelX (unaFuelX sccFuelX) r.1 q.1 r.2.1 r.2.2.1 st.hot
        ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)) = some u := hu
    unfold unaryArmX at hu2
    obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.mp hu2
    have hok : OptOK w.1 :=
      ho r.2.1 r.2.2.1 ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)) q.1 r.1 nb hB hcov hin hfl hnb
        hS' hcls hinl hI.inv.nary hI.inv.cok w hw
    subst e
    refine ⟨hok, fun b s0 hb => ?_⟩
    simp only [Treap.get_put] at hb
    split at hb
    · cases hb
      exact hok
    · exact hI.mono b s0 hb

/-- **`OptInAll` at the Hoon's passes** over `InvXO`, under (OPT-INV). -/
theorem optInAllX (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {X : RegsX R}
    {RG : R → Prop} (ho : OptInvX M R lib) :
    OptInAll (armsXC A0 env jet fold frozen X) passesH (InvXO (M := M) (H := H) lib RG) :=
  fun _ _ _ _ _ _ hI hk _ hq hp => optIn_of_ok (rootMonoX A0 ho hI hk hq hp).1

/-- **Every `%full` poke returns on the model with the Hoon's `+optimize`** (the fuelled driver at `passesH`),
from every state with `InvXO`.  Premises: those of `fullAnswersX` and (OPT-INV). -/
theorem fullAnswersXO (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {X : RegsX R}
    {RG : R → Prop} (hhe : env.he = Compiler.heSock) (hfast : FastOK env RG) (hX : RegsOK RG X)
    (hsoft : SoftRetX M R lib sccFuelX) (ho : OptInvX M R lib) :
    FullAnswers (pokeSF (armsXC A0 env jet fold frozen X) (optArm passesH)) (InvXO (M := M) (H := H) lib RG) :=
  fullAnswers_fuel _ _ (fun st s f1 f2 hI => fullAnswersX A0 hhe hfast hX hsoft st s f1 f2 hI.inv)
    (optAnswers_of_in (optInAllX A0 ho))

/-- **A `%full` poke of the model with the Hoon's `+optimize` keeps `InvXO`**, every clause, under (OPT-INV). -/
theorem fullKeepsXO (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {X : RegsX R}
    {RG : R → Prop} (hfast : FastOK env RG) (hX : RegsOK RG X) (hsoft : SoftRetX M R lib sccFuelX)
    (ho : OptInvX M R lib) (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} {s f : Noun} (hI : InvXO (M := M) (H := H) lib RG st)
    {out : Prod TM} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF (armsXC A0 env jet fold frozen X) opt st (Ovum.full s f) = some (out, st')) :
    InvXO lib RG st' := by
  obtain ⟨out', hp'⟩ := pokeSF_state _ opt hp
  refine ⟨fullKeepsX A0 hfast hX hsoft hI.inv hp', ?_⟩
  simp only [pokeS] at hp'
  obtain ⟨r, hk, hp'⟩ := Option.bind_eq_some_iff.mp hp'
  split at hp'
  · cases hp'
    exact hI.mono
  · obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp'
    cases hp2
    simp only [compileStep] at hp1
    obtain ⟨q, hq, hp1⟩ := Option.bind_eq_some_iff.mp hp1
    obtain ⟨p0, hp0, hp1⟩ := Option.map_eq_some_iff.mp hp1
    cases hp1
    simp only [if_true] at hp0
    exact (rootMonoX A0 ho hI hk hq hp0).2

end Formalization.SkaModel.Total
