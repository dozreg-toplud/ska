import proofs.Total.InstanceXRet
import proofs.Sound.Analysis.AnaFuel
import proofs.Total.PokeFuel
import proofs.Total.OptPassesTot
import proofs.Sound.Optimizer.OptRets
import proofs.Sound.Run.RetsEmitFinish

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The Hoon's `+optimize` in the poke of the model

That `+optimize` returns is a statement about its passes, about its driver and about the straight that the compile
hands it.  Here the passes are the Hoon's
(`passesH`), their part is proved (`optIn_H`, `OptPassesTot.lean`), and what is left is ONE statement about the
straight the compile gives:

* **`OptOK s`**: the input invariant of `+optimize` (`StInv`, `TotInv`, `ReadsLoop`) of a straight;
* **`OptInvX`**: the straight `+compile-unary` of the model returns has `OptOK`, on a
  state with exactly the facts under which it is proved to return (`unaryArmX_spec`).  It is the theorem
  `optInvX_of_walkPre` (`KerfProof.lean`), from `WalkPre`;
* **`InvXO`**: `InvX` and `OptOK` of every entry of `mono.cache` (a `%full` poke hands `+optimize` either a fresh
  compile or an entry of `mono.cache`, Hoon `+compiled-mono`);
* **`optInAllX`**: `OptInAll` at `passesH` over `InvXO`, under (OPT-INV);
* **`fullAnswersXO`**: every `%full` poke of the model with the fuelled `+optimize` at the Hoon's passes returns
  from every state with `InvXO`;
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt

/-- **The input invariant of `+optimize` of a straight, the part read off its blocks as a graph**: a rank and a
list of labels with `StInv`, `TotInv` and `ReadsLoop` at the Hoon's pick; plain `ReadsIn`, from which `ReadsLoop` was
made (kept for the static `EntryOK`); and `n-args` is `+count-args` of the need (used for `CacheOpt`: `+to-straight`
computes it so; of a code by subject the need is `%this` and `n-args` is 1). -/
def OptPre (s : Straight TM) : Prop :=
  ∃ (ρ : Nat → Nat) (L : List Nat), StInv ρ L s.blocks ∧ Opt.DInvR s.blocks (fun _ => True) ∧
    ReadsLoop pickH s.nargs s.blocks ∧ ReadsIn s.nargs s.blocks ∧
    Comp.countArgs s.need = some s.nargs

/-- **The input invariant of `+optimize`** of a straight: `OptPre`, and the code is well formed as to products in
parts (`Opt.RetsAnn`: in every block the `%rtl` ops stand right behind their calls and the end of the block fits the
shape of the function).  The second clause is a fact of one compile (`RW.memberDone_rets`, `RW.unary_rets`,
`proofs/Sound/Run/RetsEmitFinish.lean`), added where the compile is in hand: `memberOpt_of` (`PreOptN.lean`),
`unaryOpt_of` (`PreWire.lean`). -/
def OptOK (s : Straight TM) : Prop := OptPre s ∧ Opt.RetsAnn s

/-- `n-args` of a straight with the input invariant is `+count-args` of its need. -/
theorem OptOK.count {s : Straight TM} (h : OptOK s) : Comp.countArgs s.need = some s.nargs := by
  obtain ⟨⟨_, _, _, _, _, _, hC⟩, -⟩ := h
  exact hC

/-- A straight with the input invariant is well formed as to products in parts. -/
theorem OptOK.rets {s : Straight TM} (h : OptOK s) : Opt.RetsAnn s := h.2

/-- **No block of a straight with the input invariant ends in `[%dox ~ n]`**: the list of a `%dox` has as many
registers as its shape has leaves (`retsFin`), and a shape has a leaf. -/
theorem OptOK.noDoxNil {s : Straight TM} (h : OptOK s) :
    ∀ o b, HoonMap.get s.blocks o = some b → ∀ n, b.fin ≠ Termin.dox [] n := by
  obtain ⟨-, R, r, hw⟩ := h
  intro o b hb n e
  have hf : retsFin R r b.fin = true := (hw o b hb).2
  rw [e] at hf
  simp only [retsFin, Bool.and_eq_true, beq_iff_eq, List.length_nil] at hf
  have hpos : ∀ x : Rets, 0 < x.size := by
    intro x
    induction x with
    | one => exact Nat.one_pos
    | pair p q ihp _ => exact Nat.lt_of_lt_of_le ihp (Nat.le_add_right _ _)
  have := hpos n
  omega

/-- `OptPre` from plain `ReadsIn` (the form the rows check). -/
theorem optPre_of_reads {s : Straight TM} {ρ : Nat → Nat} {L : List Nat} (hI : StInv ρ L s.blocks)
    (hJ : Opt.DInvR s.blocks (fun _ => True)) (hR : ReadsIn s.nargs s.blocks)
    (hC : Comp.countArgs s.need = some s.nargs) : OptPre s :=
  ⟨ρ, L, hI, hJ, readsLoop_of_reads hI hJ hR, hR, hC⟩

/-- **(OPT-IN) of a straight with the input invariant**, at the Hoon's passes. -/
theorem optIn_of_ok {s : Straight TM} (h : OptOK s) : OptIn passesH s := by
  obtain ⟨⟨ρ, L, hI, hJ, hR, -⟩, -⟩ := h
  exact optIn_H hI hJ hR

/-- The fuelled `+optimize` at the Hoon's passes returns on a straight with the input invariant. -/
theorem optArmH_ret {s : Straight TM} (h : OptOK s) : ∃ s', optArm passesH s = some s' :=
  optArm_ret (optIn_of_ok h)

section
variable {M : Type → Type → Type} [Treap M] {Map : Type → Type} [HoonMap Map] {J H CR : Type}

end

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **(OPT-INV)**, proved by `optInvX_of_walkPre` (`KerfProof.lean`): the straight `+compile-unary` of the instance
returns has the input invariant of
`+optimize`, on a state with the facts under which the compile is proved to return (`unaryArmX_spec`). -/
def OptInvX (M : Type → Type → Type) [Treap M] (R : Type) (lib : Lib) : Prop :=
  ∀ (L : LongB M) (j : JX M R) (c : PokeM.Cache M TM (CRX M)) (scc : M Bell Unit) (func : Bell) (nm : Nomm),
    InvB lib L → CallsCover L.code → CallsIn L.code → realOf L.code func = some nm →
    SccsOK L.code c.sccs → (∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func) →
    InlInv L j c.rest.inl → NaryOK (Treap.tap c.nary) →
    RunSpec.Drv.CacheOK (cacheOf c) → RetsGoodX L j c.rest.rets →
    ∀ u, unaryRunX sccFuelX L j c.sccs scc c.rest.inl func (cacheX sccFuelX L j scc c)
        (unaFuelX (R := R) sccFuelX func scc L j c) = some u → OptOK u.1

/-- **The invariant with the clause of `mono.cache`**: `InvX`, and every straight of `mono.cache` has the input
invariant of `+optimize`. -/
structure InvXO (lib : Lib) (st : CSt M TM (JX M R) H (CRX M)) : Prop where
  inv : InvX lib st
  mono : ∀ b s, Treap.get st.cache.mono b = some s → OptOK s

/-- **`InvXO` holds of the empty state**. -/
theorem invXO_empty (lib : Lib) {reg : R} (hot : H) :
    InvXO lib (⟨⟨Treap.empty, Treap.empty, Treap.empty⟩, ⟨reg, Treap.empty, Treap.empty⟩, hot,
      ⟨Treap.empty, Treap.empty, Treap.empty, ⟨Treap.empty, Treap.empty, Treap.empty⟩⟩⟩ :
        CSt M TM (JX M R) H (CRX M)) where
  inv := invX_empty lib hot
  mono := fun b s h => by simp [Treap.get_empty] at h

/-- **What `+compiled-mono` gives at the root of a `%full` poke**, under (OPT-INV): a straight with the input
invariant of `+optimize`, and a `mono.cache` whose every entry has it. -/
theorem rootMonoX (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {X : RegsX R}
    (ho : OptInvX M R lib) {st : CSt M TM (JX M R) H (CRX M)}
    (hI : InvXO (M := M) (H := H) lib st) {s f : Noun} {r : Bell × LongB M × JX M R × Noun}
    (hk : (armsXC A0 env jet fold frozen X).skaPoke s f st.long st.jets st.hot = some r)
    {q : M Bell Unit × M Bell (M Bell Unit)}
    (hq : (armsXC A0 env jet fold frozen X).sccOf r.1 r.2.1 st.cache.sccs = some q)
    {p : Straight TM × PokeM.Cache M TM (CRX M)}
    (hp : compiledMono (armsXC A0 env jet fold frozen X)
      { long := r.2.1, jets := r.2.2.1, hot := st.hot, cache := { st.cache with sccs := q.2 } } r.1 q.1 = some p) :
    OptOK p.1 ∧ ∀ b s, Treap.get p.2.mono b = some s → OptOK s := by
  have hk' : scanArmX env jet fold frozen (anaFuel env (regX X)) bakeFuel X s f st.long st.jets st.hot
      = some r := hk
  obtain ⟨hB, hcov, hin, ⟨nb, hnb⟩, hold, -, -⟩ :=
    scanArmX_keeps hI.inv.scan.invB hI.inv.cover hI.inv.callsIn hk'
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
    obtain ⟨rt, w, rs, -, hw, -, e⟩ := unaryArmX_some.mp hu2
    have hrg : RetsGoodX r.2.1 r.2.2.1 st.cache.rest.rets :=
      retsGoodX_scan hI.inv.scan.invB hI.inv.cover hI.inv.callsIn hB hcov hold
        (sccRead_sccT sccFuelX_ok hI.inv.sccs hI.inv.callsIn) hI.inv.rets
    have hok : OptOK w.1 :=
      ho r.2.1 r.2.2.1 ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)) q.1 r.1 nb hB hcov hin hnb
        hS' hcls hinl hI.inv.nary hI.inv.cok hrg w hw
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
    (ho : OptInvX M R lib) :
    OptInAll (armsXC A0 env jet fold frozen X) passesH (InvXO (M := M) (H := H) lib) :=
  fun _ _ _ _ _ _ hI hk _ hq hp => optIn_of_ok (rootMonoX A0 ho hI hk hq hp).1

/-- **Every `%full` poke returns on the model with the Hoon's `+optimize`** (the fuelled driver at `passesH`),
from every state with `InvXO`.  Premises: those of `fullAnswersX` and (OPT-INV). -/
theorem fullAnswersXO (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {X : RegsX R}
    (hhe : env.he = Compiler.heSock) (hfast : FastOK env) (hX : RegsOK X)
    (hsoft : SoftRetX M R lib sccFuelX) (ho : OptInvX M R lib) :
    FullAnswers (pokeSF (armsXC A0 env jet fold frozen X) (optArm passesH)) (InvXO (M := M) (H := H) lib) :=
  fullAnswers_fuel _ _ (fun st s f1 f2 hI => fullAnswersX A0 hhe hfast hX hsoft st s f1 f2 hI.inv)
    (optAnswers_of_in (optInAllX A0 ho))

end Formalization.SkaModel.Total
