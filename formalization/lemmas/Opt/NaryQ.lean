import lemmas.Opt.FlatFinish
import lemmas.Total.DireRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# A predicate of the straights of `nary.cache`, kept by the pokes (track OPT, run one; the invariant twin, nary)

The totality track's invariant `InvXN` says that every straight of `nary.cache` has `OptOK`; its proof
(`Total.stepKeepsN`, `lemmas/Total/DireRet.lean`) reads the driver through `naryQ_unaryArm` / `naryQ_sccArm`
(`NaryWire.lean`), which hold for ANY predicate `Q` that a compile by arguments gives (`MemberQ Q`).  This file is
that proof at a general `Q`, beside `InvXN` (nothing under `lemmas/Total` changes):

* **`InvQ Q lib RG st`**: `InvXN lib RG st`, and every straight of `nary.cache` has `Q` at its bell.
* **`stepKeepsQ`**, **`direKeepsQ`**, **`fullKeepsQ`**, **`fastKeepsQ`**: the compile step and the three pokes keep
  `InvQ` (the text of `stepKeepsN` & co. with `Q` in the place of `OptOK`).
* **`pokeKeepsQI`**: the two pokes the interpreter issues keep `InvQ Q lib RGN` on the instance, from `MemberQ Q`
  and the premises of `pokeKeepsNI`.
* **`invQ_emptyN`**: the empty state has `InvQ Q lib RGN`.
* **`pokeKeepsPois`**: its instance at "the straight has a poison certificate" (`memberQ_pois`, `FlatFinish.lean`).

NOT here: the straights of `mono.cache` (the compile by subject; a twin of `Total/OptWire.lean`), and the place of
the new conjunct in the invariant of the top (`InvG` is the final track's).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Opt

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **`InvXN` with a predicate of the straights of `nary.cache`.** -/
structure InvQ (Q : Bell → Straight TM → Prop) (lib : Lib) (RG : R → Prop) (st : CSt M TM (JX M R) H (CRX M)) :
    Prop where
  n : InvXN lib RG st
  q : ∀ b s, Treap.get st.cache.nary b = some s → Q b s

/-- **The compile step of a poke keeps `Q` of `nary.cache` when it returns** (the text of `Total.stepKeepsN`). -/
theorem stepKeepsQ {Q : Bell → Straight TM → Prop} (hQ : MemberQ Q) {A : Arms M TM (JX M R) H (CRX M)}
    (hA : StepArms A) {lib : Lib} {RG : R → Prop} (hsoft : SoftRetX M R lib sccFuelX)
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXN (M := M) (H := H) lib RG st)
    (hQc : ∀ b s, Treap.get st.cache.nary b = some s → Q b s) {b : Bell} {m : Bool}
    {p : Straight TM × CSt M TM (JX M R) H (CRX M)} (h : compileStepF A opt st b m = some p) :
    ∀ b' s, Treap.get p.2.cache.nary b' = some s → Q b' s := by
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  show ∀ b' s, Treap.get p0.2.nary b' = some s → Q b' s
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
      exact hQc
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
      exact naryQ_unaryArm hQ hsoft
        (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hB hJ.cover hJ.callsIn hJ.flags hnb hS'
        hcls hJ.inl hJ.nary hJ.cok hQc hu
  | false =>
    simp only [Bool.false_eq_true, if_false] at hp0
    unfold compiledNary at hp0
    split at hp0
    · cases hp0
      exact hQc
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
      exact naryQ_sccArm hQ hsoft
        (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hB hJ.cover hJ.callsIn hJ.flags hnb hS'
        hcls hJ.inl hJ.nary hJ.cok hQc hu

/-- **A `%dire` poke keeps `InvQ` when it returns.** -/
theorem direKeepsQ {Q : Bell → Straight TM → Prop} (hQ : MemberQ Q) {A : Arms M TM (JX M R) H (CRX M)}
    (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    (hsoft : SoftRetX M R lib sccFuelX) (ho : OptInvX M R lib) (hN : MemberOpt)
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvQ (M := M) (H := H) Q lib RG st) {b : Bell} {m : Bool}
    {out : Prod TM} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF A opt st (Ovum.dire b m) = some (out, st')) : InvQ Q lib RG st' := by
  refine ⟨direKeepsN hA hsoft ho hN opt hI.n hp, ?_⟩
  simp only [pokeSF] at hp
  obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
  cases hp2
  exact stepKeepsQ hQ hA hsoft opt hI.n hI.q hp1

/-- **A `%full` poke keeps `InvQ` when it returns.** -/
theorem fullKeepsQ {Q : Bell → Straight TM → Prop} (hQ : MemberQ Q) (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib}
    {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {X : RegsX R}
    {RG : R → Prop} (hfast : FastOK env RG) (hX : RegsOK RG X) (hsoft : SoftRetX M R lib sccFuelX)
    (ho : OptInvX M R lib) (hN : MemberOpt) (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} {s f : Noun} (hI : InvQ (M := M) (H := H) Q lib RG st)
    {out : Prod TM} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF (armsXC A0 env jet fold frozen X) opt st (Ovum.full s f) = some (out, st'))
    (hA : StepArms (armsXC A0 env jet fold frozen X)) : InvQ Q lib RG st' := by
  refine ⟨fullKeepsN A0 hfast hX hsoft ho hN opt hI.n hp hA, ?_⟩
  simp only [pokeSF] at hp
  obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
  have hI1 : InvXN lib RG ({ st with long := r.2.1, jets := r.2.2.1 } : CSt M TM (JX M R) H (CRX M)) :=
    ⟨scanKeepsD A0 hfast hX hI.n.inv hk, hI.n.nary⟩
  split at hp
  · cases hp
    exact hI.q
  · obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    exact stepKeepsQ hQ hA hsoft opt hI1 hI.q hp1

/-- **A `%fast` poke keeps `InvQ Q lib RGN` when it returns**: the cache is kept or dropped. -/
theorem fastKeepsQ {Q : Bell → Straight TM → Prop} (Ar : Arms M TM (JX M Total.Regs) H (CRX M))
    (hA : Ar.fastPoke = fastPokeN) {lib : Lib}
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Total.Regs) H (CRX M)} {reset : Bool} {p : Noun}
    (hI : InvQ (M := M) (H := H) Q lib RGN st) {out : Prod TM} {st' : CSt M TM (JX M Total.Regs) H (CRX M)}
    (hp : pokeSF Ar opt st (Ovum.fast reset p) = some (out, st')) : InvQ Q lib RGN st' := by
  refine ⟨fastKeepsN Ar hA opt hI.n hp, ?_⟩
  simp only [pokeSF, hA] at hp
  obtain ⟨q, hq, hp'⟩ := Option.map_eq_some_iff.mp hp
  cases hp'
  have hc := fastPokeN_cache hq
  intro b s hb
  have hb' : Treap.get q.2.nary b = some s := hb
  rcases hc with e | e
  · rw [e] at hb'
    exact hI.q b s hb'
  · rw [e] at hb'
    simp [dropCache, Treap.get_empty] at hb'

/-- **The two pokes that the interpreter issues keep `InvQ Q lib RGN`** on the instance. -/
theorem pokeKeepsQI {Q : Bell → Straight TM → Prop} (hQ : MemberQ Q) (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    {lib : Lib} {env : Env Total.Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs lib sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) (opt : Straight TM → Option (Straight TM)) :
    PokeKeeps (pokeSF (armsI A0 env fold frozen) opt) (InvQ (M := M) (H := H) Q lib RGN) where
  dire := fun _ _ _ _ _ hI hp =>
    direKeepsQ hQ (stepArms_I A0 env fold frozen) hsoft (optInvX_of_walkPre hW hsoft) (memberOpt_of hWN hF) opt hI hp
  full := fun _ _ _ _ _ hI hp =>
    fullKeepsQ hQ _ (fastOK_N hrf) regsOK_N hsoft (optInvX_of_walkPre hW hsoft) (memberOpt_of hWN hF) opt hI hp
      (stepArms_I A0 env fold frozen)

/-- **The empty state has `InvQ Q lib RGN`**, for every `Q`. -/
theorem invQ_emptyN (Q : Bell → Straight TM → Prop) (lib : Lib) (hot : H) :
    InvQ (M := M) Q lib RGN (emptyN hot) :=
  ⟨invXN_emptyN lib hot, fun b s h => by simp [emptyN, Treap.get_empty] at h⟩

/-- **The pokes keep "every straight of `nary.cache` has a poison certificate"** on the instance, under the
premises of `memberQ_pois`. -/
theorem pokeKeepsPois (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {lib : Lib} {env : Env Total.Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs lib sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hC : CoerceMid) (hS : SoftMid) (hP : PesMid) (hSR : SoftRum) (hPF : PesFlat)
    (opt : Straight TM → Option (Straight TM)) :
    PokeKeeps (pokeSF (armsI A0 env fold frozen) opt)
      (InvQ (M := M) (H := H) (fun _ s => ∃ W, Glue.PoisAnn (HoonMap.get s.blocks) W) lib RGN) :=
  pokeKeepsQI (memberQ_pois hWN hC hS hP hSR hPF) A0 hrf hsoft hW hWN (finishOpt_of_steps hC hS hP) opt

end Formalization.SkaModel.Opt

#check @Formalization.SkaModel.Opt.stepKeepsQ
#check @Formalization.SkaModel.Opt.pokeKeepsQI
#check @Formalization.SkaModel.Opt.pokeKeepsPois
#print axioms Formalization.SkaModel.Opt.stepKeepsQ
#print axioms Formalization.SkaModel.Opt.fastKeepsQ
#print axioms Formalization.SkaModel.Opt.pokeKeepsQI
#print axioms Formalization.SkaModel.Opt.pokeKeepsPois
#check @Formalization.SkaModel.Opt.invQ_emptyN
#check @Formalization.SkaModel.Opt.fastKeepsQ
#print axioms Formalization.SkaModel.Opt.invQ_emptyN
