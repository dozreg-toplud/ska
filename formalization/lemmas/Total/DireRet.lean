import lemmas.Total.NaryWire
import lemmas.Total.GapFields

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# A `%dire` poke returns (track TOT, run twenty-one, task 2)

The interpreter's step issues `[%dire b mono]` pokes (`+eval-blob` at a call, `+eval-mook` at a `%meaf` frame);
the contract needs them to return.  A `%dire` poke is `+scc-of`, then `+compiled-mono` or `+compiled-nary`, then
`+optimize` (Hoon 10021 to 10030).  `+optimize` returns on a straight with its input invariant `OptOK`; by
subject that is (OPT-INV) (`OptInvX`, a theorem under `WalkPre`); by arguments it is `OptOK` of an entry of
`nary.cache`, old or new.

* **`InvXN`**: `InvXD`, and every straight of `nary.cache` has `OptOK`;
* **`stepKeepsN`**, **`direKeepsN`**, **`fullKeepsN`**, **`fastKeepsN`**: the compile step and the three pokes keep
  it when they return;
* **`stepAnswersN`**: the compile step with the Hoon's `+optimize` RETURNS at a bell with code, by subject and by
  arguments;
* **`direAnswersI`**: from every state of the full model-level reach, a `%dire` poke at a bell with code returns,
  in either mode; `reachI_invN`: every such state has `InvXN`.

Premises of the instance theorems: `env.registerFast = registerFastN`, (SOFT-RET) (`SoftRetX`), `WalkPre`, and
for the straights by arguments `WalkPreN` (the walk's, track RN1) and `FinishOpt` (the steps behind the walk at
mono `|`: a NAMED PREMISE, ours, not proved): `PreOptN.lean`.  A bell with no code: the poke does not return (the
compile reads the code of the bell), and the contract asks no such poke.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **The invariant with (OPT-INV) of `nary.cache`**: `InvXD`, and every straight of `nary.cache` has the input
invariant of `+optimize`. -/
structure InvXN (lib : Lib) (RG : R → Prop) (st : CSt M TM (JX M R) H (CRX M)) : Prop where
  inv : InvXD lib RG st
  nary : ∀ b s, Treap.get st.cache.nary b = some s → OptOK s

/-- **`InvXN` holds of the empty state**, with registrations in `RG`. -/
theorem invXN_empty (lib : Lib) {RG : R → Prop} {reg : R} (hR : RG reg) (hot : H) :
    InvXN lib RG (⟨⟨Treap.empty, Treap.empty, Treap.empty⟩, ⟨reg, Treap.empty, Treap.empty⟩, hot,
      ⟨Treap.empty, Treap.empty, Treap.empty, ⟨Treap.empty, Treap.empty⟩⟩⟩ : CSt M TM (JX M R) H (CRX M)) where
  inv := invXD_empty lib hR hot
  nary := fun b s h => by simp [Treap.get_empty] at h

/-! ## The compile step -/

/-- **The compile step of a poke keeps `InvXN` when it returns**, at any bell, by subject or by arguments. -/
theorem stepKeepsN {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    (hsoft : SoftRetX M R lib sccFuelX) (ho : OptInvX M R lib) (hN : MemberOpt)
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXN (M := M) (H := H) lib RG st) {b : Bell} {m : Bool}
    {p : Straight TM × CSt M TM (JX M R) H (CRX M)} (h : compileStepF A opt st b m = some p) :
    InvXN lib RG p.2 := by
  refine ⟨stepKeepsD hA hsoft ho opt hI.inv h, ?_⟩
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  show ∀ b' s, Treap.get p0.2.nary b' = some s → OptOK s
  rw [hA.sccOf] at hq
  have hq' : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q := hq
  have hJ := hI.inv.inv.inv
  have hB := hJ.scan.invB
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
    · cases hp0
      exact hI.nary
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      rw [hA.unary] at hu
      have hbc := (unaryArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu).1
      obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hbc hq'
      obtain ⟨e0, he0⟩ := hbc
      have hnb : realOf st.long.code b = some e0.nomm := by
        unfold realOf
        rw [he0]
        rfl
      exact naryQ_unaryArm (memberQ_opt hN) hsoft
        (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hB hJ.cover hJ.callsIn hJ.flags hnb hS'
        hcls hJ.inl hJ.nary hJ.cok hI.nary hu
  | false =>
    simp only [Bool.false_eq_true, if_false] at hp0
    unfold compiledNary at hp0
    split at hp0
    · cases hp0
      exact hI.nary
    · rename_i hmiss
      obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, hs0, e⟩ := Option.map_eq_some_iff.mp hp0
      cases e
      rw [hA.scc] at hu
      obtain ⟨k1, k2⟩ :=
        sccArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu
      have hbc : ∃ e, Treap.get st.long.code b = some e := by
        rcases k1 b s0 (k2 b s0 hs0) with ⟨s1, hs1⟩ | hc
        · cases hs1.symm.trans hmiss
        · exact hc
      obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hbc hq'
      obtain ⟨e0, he0⟩ := hbc
      have hnb : realOf st.long.code b = some e0.nomm := by
        unfold realOf
        rw [he0]
        rfl
      exact naryQ_sccArm (memberQ_opt hN) hsoft
        (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hB hJ.cover hJ.callsIn hJ.flags hnb hS'
        hcls hJ.inl hJ.nary hJ.cok hI.nary hu

/-- **The compile step with the Hoon's `+optimize` returns at a bell with code**, by subject and by arguments,
from a state with `InvXN`. -/
theorem stepAnswersN {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    (hsoft : SoftRetX M R lib sccFuelX) (ho : OptInvX M R lib) (hN : MemberOpt)
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXN (M := M) (H := H) lib RG st) {b : Bell}
    (hbc : ∃ e, Treap.get st.long.code b = some e) (m : Bool) :
    ∃ p, compileStepF A (optArm passesH) st b m = some p := by
  have hJ := hI.inv.inv.inv
  have hB := hJ.scan.invB
  obtain ⟨q, hq⟩ := sccFuelX_ok b st.long st.cache.sccs
  obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hbc hq
  obtain ⟨e0, he0⟩ := hbc
  have hnb : realOf st.long.code b = some e0.nomm := by
    unfold realOf
    rw [he0]
    rfl
  have hqA : A.sccOf b st.long st.cache.sccs = some q := by
    rw [hA.sccOf]
    exact hq
  have hT0 : SccT st.long.code (sccX sccFuelX st.long st.cache.sccs q.1) :=
    sccX_sccT sccFuelX_ok hJ.sccs hJ.callsIn hcls
  have hinl1 : InlInv st.long st.jets ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)).rest.inl :=
    hJ.inl
  have h1 : ∃ p0, (if m then compiledMono A ({ st with cache := { st.cache with sccs := q.2 } } :
        CSt M TM (JX M R) H (CRX M)) b q.1
      else compiledNary A ({ st with cache := { st.cache with sccs := q.2 } } : CSt M TM (JX M R) H (CRX M)) b q.1)
        = some p0 ∧ OptOK p0.1 := by
    cases m with
    | true =>
      simp only [if_true]
      cases hm : Treap.get st.cache.mono b with
      | some s0 =>
        exact ⟨(s0, ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))), by simp [compiledMono, hm],
          hI.inv.inv.mono b s0 hm⟩
      | none =>
        obtain ⟨u, hu, -⟩ := unaryArmX_spec sccFuelX_ok hB hJ.cover hJ.callsIn hJ.flags hnb
          ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)) hS' hcls
          (fun b hb => hsoft _ _ _ _ hB hJ.cover hJ.callsIn hJ.flags hS' b hb) hJ.inl hJ.nary hJ.cok st.hot
        have hu0 := hu
        unfold unaryArmX at hu
        obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.mp hu
        have hok : OptOK w.1 :=
          ho st.long st.jets ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)) q.1 b e0.nomm hB hJ.cover
            hJ.callsIn hJ.flags hnb hS' hcls hJ.inl hJ.nary hJ.cok w hw
        refine ⟨(u.1.1, { u.2 with mono := Treap.put u.2.mono b u.1.1 }), ?_, ?_⟩
        · simp [compiledMono, hm, hA.unary, hu0]
        · rw [← e]
          exact hok
    | false =>
      simp only [Bool.false_eq_true, if_false]
      cases hm : Treap.get st.cache.nary b with
      | some s0 =>
        exact ⟨(s0, ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))), by simp [compiledNary, hm],
          hI.nary b s0 hm⟩
      | none =>
        obtain ⟨u, hu, -, -, -, -, s, hs⟩ := sccArmX_spec sccFuelX_ok hB hJ.cover hJ.callsIn hJ.flags hnb
          ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)) hS' hcls
          (fun b hb => hsoft _ _ _ _ hB hJ.cover hJ.callsIn hJ.flags hS' b hb) hJ.inl hJ.nary hJ.cok st.hot
        have hk := (sccArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0
          hu).2 b s hs
        have hok : OptOK s := naryQ_sccArm (memberQ_opt hN) hsoft
          (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hB hJ.cover hJ.callsIn hJ.flags hnb hS'
          hcls hJ.inl hJ.nary hJ.cok hI.nary hu b s hk
        refine ⟨(s, u.2), ?_, hok⟩
        simp [compiledNary, hm, hA.scc, hu, hs]
  obtain ⟨p0, hp0, hok⟩ := h1
  obtain ⟨s', hs'⟩ := optArmH_ret hok
  unfold compileStepF
  exact ⟨_, Option.bind_eq_some_iff.mpr ⟨q, hqA, Option.bind_eq_some_iff.mpr ⟨p0, hp0,
    Option.map_eq_some_iff.mpr ⟨s', hs', rfl⟩⟩⟩⟩

/-! ## The pokes -/

/-- **A `%dire` poke keeps `InvXN` when it returns.** -/
theorem direKeepsN {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    (hsoft : SoftRetX M R lib sccFuelX) (ho : OptInvX M R lib) (hN : MemberOpt)
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXN (M := M) (H := H) lib RG st) {b : Bell} {m : Bool}
    {out : Prod TM} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF A opt st (Ovum.dire b m) = some (out, st')) : InvXN lib RG st' := by
  simp only [pokeSF] at hp
  obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
  cases hp2
  exact stepKeepsN hA hsoft ho hN opt hI hp1

/-- **A `%dire` poke with the Hoon's `+optimize` returns at a bell with code**, in either mode, from a state with
`InvXN`. -/
theorem direAnswersN {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    (hsoft : SoftRetX M R lib sccFuelX) (ho : OptInvX M R lib) (hN : MemberOpt)
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXN (M := M) (H := H) lib RG st) {b : Bell}
    (hbc : ∃ e, Treap.get st.long.code b = some e) (m : Bool) :
    ∃ r, pokeSF A (optArm passesH) st (Ovum.dire b m) = some r := by
  obtain ⟨p, hp⟩ := stepAnswersN hA hsoft ho hN hI hbc m
  exact ⟨(Prod.ir b p.1 (Noun.atom 0), p.2), by simp only [pokeSF, hp, Option.map_some]⟩

/-- **A `%full` poke keeps `InvXN` when it returns.** -/
theorem fullKeepsN (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {X : RegsX R}
    {RG : R → Prop} (hfast : FastOK env RG) (hX : RegsOK RG X) (hsoft : SoftRetX M R lib sccFuelX)
    (ho : OptInvX M R lib) (hN : MemberOpt) (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} {s f : Noun} (hI : InvXN (M := M) (H := H) lib RG st)
    {out : Prod TM} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF (armsXC A0 env jet fold frozen X) opt st (Ovum.full s f) = some (out, st'))
    (hA : StepArms (armsXC A0 env jet fold frozen X)) : InvXN lib RG st' := by
  simp only [pokeSF] at hp
  obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
  have hI1 : InvXN lib RG ({ st with long := r.2.1, jets := r.2.2.1 } : CSt M TM (JX M R) H (CRX M)) :=
    ⟨scanKeepsD A0 hfast hX hI.inv hk, hI.nary⟩
  split at hp
  · cases hp
    exact hI1
  · obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    exact stepKeepsN hA hsoft ho hN opt hI1 hp1

/-- **A `%fast` poke keeps `InvXN lib RGN` when it returns**: the cache is kept or dropped. -/
theorem fastKeepsN (Ar : Arms M TM (JX M Regs) H (CRX M)) (hA : Ar.fastPoke = fastPokeN) {lib : Lib}
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Regs) H (CRX M)} {reset : Bool} {p : Noun}
    (hI : InvXN (M := M) (H := H) lib RGN st) {out : Prod TM} {st' : CSt M TM (JX M Regs) H (CRX M)}
    (hp : pokeSF Ar opt st (Ovum.fast reset p) = some (out, st')) : InvXN lib RGN st' := by
  have h0 := fastKeepsD Ar hA opt hI.inv hp
  simp only [pokeSF, hA] at hp
  obtain ⟨q, hq, hp'⟩ := Option.map_eq_some_iff.mp hp
  cases hp'
  have hc := fastPokeN_cache hq
  refine ⟨h0, fun b s hb => ?_⟩
  have hb' : Treap.get q.2.nary b = some s := hb
  rcases hc with e | e
  · rw [e] at hb'
    exact hI.nary b s hb'
  · rw [e] at hb'
    simp [dropCache, Treap.get_empty] at hb'

/-! ## The instance, and the full model-level reach -/

/-- **The two pokes that the interpreter issues keep `InvXN lib RGN`** on the instance. -/
theorem pokeKeepsNI (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) (opt : Straight TM → Option (Straight TM)) :
    PokeKeeps (pokeSF (armsI A0 env fold frozen) opt) (InvXN (M := M) (H := H) lib RGN) where
  dire := fun _ _ _ _ _ hI hp =>
    direKeepsN (stepArms_I A0 env fold frozen) hsoft (optInvX_of_walkPre hW hsoft) (memberOpt_of hWN hF) opt hI hp
  full := fun _ _ _ _ _ hI hp =>
    fullKeepsN _ (fastOK_N hrf) regsOK_N hsoft (optInvX_of_walkPre hW hsoft) (memberOpt_of hWN hF) opt hI hp
      (stepArms_I A0 env fold frozen)

/-- The empty state has `InvXN lib RGN`. -/
theorem invXN_emptyN (lib : Lib) (hot : H) : InvXN (M := M) lib RGN (emptyN hot) :=
  invXN_empty lib (rgN_empty (A 0)) hot

/-- **Every state of the full model-level reach has `InvXN lib RGN`.** -/
theorem reachI_invN (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) (hot : H) {st : CSt M TM (JX M Regs) H (CRX M)}
    (h : ReachI lib (pokeSF (armsI A0 env fold frozen) (optArm passesH)) (emptyN hot) st) : InvXN lib RGN st :=
  reachI_keeps lib (pokeKeepsNI A0 hrf hsoft hW hWN hF _)
    (fun _ _ _ _ _ hI hp => fastKeepsN (armsI A0 env fold frozen) rfl _ hI hp) (invXN_emptyN lib hot) h

/-- **A `%dire` poke at a bell with code returns from every state of the full model-level reach**, by subject
and by arguments. -/
theorem direAnswersI (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) (hot : H) {st : CSt M TM (JX M Regs) H (CRX M)}
    (h : ReachI lib (pokeSF (armsI A0 env fold frozen) (optArm passesH)) (emptyN hot) st) {b : Bell}
    (hb : ∃ e, Treap.get st.long.code b = some e) (m : Bool) :
    ∃ r, pokeSF (armsI A0 env fold frozen) (optArm passesH) st (Ovum.dire b m) = some r :=
  direAnswersN (stepArms_I A0 env fold frozen) hsoft (optInvX_of_walkPre hW hsoft) (memberOpt_of hWN hF)
    (reachI_invN A0 hrf hsoft hW hWN hF hot h) hb m

end Formalization.SkaModel.Total
