import proofs.Sound.Compile.FinSoundJoint
import proofs.Sound.Optimizer.ArPasses

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The counts of the calls, on states

A call by arguments of a straight passes the registers that `+need-ord-alloc-regs` gave for the need of the callee
that the compile read (`AR.memberDone_sites`, `AR.unaryDone_sites`, `proofs/Sound/Run/ArFinish.lean`).  The code that
a later `%dire` answers with for the callee has the same need (the ghost table and (NEED-KEEPS),
`proofs/Sound/Compile/FinGhostTab.lean`), and its count of arguments is the count of that need.  This file states
the invariant of states that joins the two and proves that the pokes of the instance keep it.

* `ArN pk st b n`: at the state `st` a `%dire` of `b` by arguments answers with code whose need counts `n`
  registers (`AR.cntN`).  It only grows over the pokes (`ArN.mono`, from (NEED-KEEPS)).
* `ArQ pk st Q`: every straight of the ghost table `Q` and of `mono.cache` has, at every call by arguments and
  every `%hmp`, `ArN` of the bell at the number of registers passed (`AR.SitesB`).
* `InvAr pk st`: the joint invariant, (GK-READ-T), and a ghost table with `ArQ`.  It has its own ghost table, so
  that it stands beside `InvGL` (`FinSoundJoint.lean`) and needs none of the contract.
* `invAr_step`, `invAr_fast`, `invAr_emptyN`: a `%dire`, a `%full` and a `%fast` poke of the instance keep `InvAr`,
  and the empty state has it.  An old entry keeps its counts because `ArN` only grows; an entry that is born has
  them by the walk, at the needs of its environment, which are needs of the ghost table behind the poke
  (`NaryOKBL`, `MonoOKBL`), which are the needs a `%dire` answers with (the clause `ask`).  The environment's
  `sof` is false at the need `this` (`EnvOK.sofThis`), which the walk takes: a soft call with a memo key that is a
  cell would be written by arguments with one register.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **At the state `st` a `%dire` of `b` by arguments answers with code whose need counts `n` registers.** -/
def ArN (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (st : StX M H) : Bell → Nat → Prop :=
  fun b n => ∃ nd, SkaModel.needOf pk st b false = some nd ∧ AR.cntN nd = n

theorem ArN.mono {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st st' : StX M H}
    (hle : SkaModel.needOf pk st ≤ SkaModel.needOf pk st') {b : Bell} {n : Nat} (h : ArN pk st b n) :
    ArN pk st' b n :=
  let ⟨nd, h1, h2⟩ := h
  ⟨nd, hle b false nd h1, h2⟩

/-- **Every straight of the ghost table and of `mono.cache` passes, at every call by arguments, the count of the
need a `%dire` answers with.** -/
structure ArQ (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (st : StX M H)
    (Q : Bell → Option (Straight TM)) : Prop where
  nary : ∀ a s, Q a = some s → AR.SitesB (ArN pk st) s.blocks
  mono : ∀ a s, Treap.get st.cache.mono a = some s → AR.SitesB (ArN pk st) s.blocks

/-- **The invariant of the counts on states.** -/
def InvAr (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (st : StX M H) : Prop :=
  InvJ st ∧ ReadStTJ st ∧ ∃ Q, GhostJ pk st Q ∧ ArQ pk st Q

/-- The environment of a birth is ok for `ArN` at the state of the birth: its needs are needs of the ghost
table, which a `%dire` answers with. -/
theorem envOK_born {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st : StX M H}
    {Q : Bell → Option (Straight TM)} (hQ : GhostJ pk st Q) {env : CallEnv}
    (hnd : ∀ a nd, env.need a = some nd → gneed Q a = some nd)
    (hsof : ∀ ka p q b, env.sof ka p q b NeedOrd.this = false) : AR.envOK (ArN pk st) env := by
  haveI : Comp.LibAt Comp.libRow := ⟨⟩
  exact ⟨fun a nd ha => ⟨nd, (hQ Comp.libRow (A 0)).ask a nd (hnd a nd ha), rfl⟩, hsof⟩

/-- An entry by arguments has the counts at the state of its birth. -/
theorem sites_naryBorn {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st : StX M H}
    {Q : Bell → Option (Straight TM)} (hQ : GhostJ pk st Q) {P : RetsOf} {b : Bell} {s : Straight TM}
    (h : NaryBornL st Q P b s (A 0)) : AR.SitesB (ArN pk st) s.blocks := by
  haveI : Comp.LibAt Comp.libRow := ⟨⟩
  obtain ⟨sccs, scc, -, nm, -, env, snd, sf, keep, was, prev, topB, hel, fre, out, hnd, hEnv, -, -, hmd, rfl, -⟩ := h
  exact AR.memberDone_sites (envOK_born hQ hnd (hEnv Comp.libRow).sofThis) hmd

/-- An entry by subject has the counts at the state of its birth. -/
theorem sites_monoBorn {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st : StX M H}
    {Q : Bell → Option (Straight TM)} (hQ : GhostJ pk st Q) {P : RetsOf} {b : Bell} {s : Straight TM}
    (h : MonoBornL st Q P b s (A 0)) : AR.SitesB (ArN pk st) s.blocks := by
  haveI : Comp.LibAt Comp.libRow := ⟨⟩
  obtain ⟨nm, -, env, snd, hnd, hEnv, hud, -⟩ := h
  exact AR.unaryDone_sites (envOK_born hQ hnd (hEnv Comp.libRow).sofThis) hud

/-- **`ArQ` behind a `%dire` or a `%full` poke**: an old entry keeps its counts by (NEED-KEEPS), a new one has
them by the walk at the state behind. -/
theorem arQ_step {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st st' : StX M H}
    {Q Q' : Bell → Option (Straight TM)} {P : RetsOf} (hc : ArQ pk st Q)
    (hle : SkaModel.needOf pk st ≤ SkaModel.needOf pk st') (hQ' : GhostJ pk st' Q')
    (hb : ∀ b s, Q' b = some s → Q b = some s ∨ ∀ gul, NaryBornL st' Q' P b s gul)
    (hm : ∀ b s, Treap.get st'.cache.mono b = some s →
      Treap.get st.cache.mono b = some s ∨ ∀ gul, MonoBornL st' Q' P b s gul) : ArQ pk st' Q' where
  nary := fun b s h => by
    rcases hb b s h with h1 | h1
    · exact (hc.nary b s h1).mono fun a n => ArN.mono hle
    · exact sites_naryBorn hQ' (h1 (A 0))
  mono := fun b s h => by
    rcases hm b s h with h1 | h1
    · exact (hc.mono b s h1).mono fun a n => ArN.mono hle
    · exact sites_monoBorn hQ' (h1 (A 0))

/-- **A `%dire` or a `%full` poke of the instance keeps `InvAr`**, and the needs a `%dire` answers with only
grow over it. -/
theorem invAr_step (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt) {st st' : StX M H} {o : Ovum} {p : Prod TM}
    (hI : InvAr (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st)
    (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st')) :
    InvAr (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st' ∧
      SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ≤
        SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st' := by
  haveI : Comp.LibAt Comp.libRow := ⟨⟩
  have hT := tabLawsI (M := M) (H := H) A0 (env := env) (fold := fold) (frozen := frozen) hsoft hW hWN hF
  obtain ⟨hJ, hR, Q, hQ, hc⟩ := hI
  rcases ho with ⟨b, m, rfl⟩ | ⟨s, f, rfl⟩
  · obtain ⟨Q', hTb, hR', hk, hb, hm⟩ :=
      (ghostKeepsLT (libS := Comp.libRow) A0 hsoft hW hWN hF hT.reg hT.run).dire st Q b m p st' hJ hQ hR hp
    have hle := (needKeepsJ (libS := Comp.libRow) A0 (hsoft Comp.libRow) hW hWN hF).dire st b m p st' hJ hp
    have hJ' := (pokeKeepsJ A0 hsoft hW hWN hF _).dire st b m p st' hJ hp
    have hA' := ghostJ_step hQ hle hTb hk
    exact ⟨⟨hJ', hR', Q', hA', arQ_step hc hle hA' hb hm⟩, hle⟩
  · obtain ⟨Q', hTb, hR', hk, hb, hm⟩ :=
      (ghostKeepsLT (libS := Comp.libRow) A0 hsoft hW hWN hF hT.reg hT.run).full st Q s f p st' hJ hQ hR hp
    have hle := (needKeepsJ (libS := Comp.libRow) A0 (hsoft Comp.libRow) hW hWN hF).full st s f p st' hJ hp
    have hJ' := (pokeKeepsJ A0 hsoft hW hWN hF _).full st s f p st' hJ hp
    have hA' := ghostJ_step hQ hle hTb hk
    exact ⟨⟨hJ', hR', Q', hA', arQ_step hc hle hA' hb hm⟩, hle⟩

/-- **`InvAr` at the empty state.** -/
theorem invAr_emptyN (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (env : Env Total.Regs)
    (fold frozen : Bool) (opt : Straight TM → Option (Straight TM)) (hot : H) :
    InvAr (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) opt) (emptyN hot) :=
  ⟨invJ_emptyN hot, readStTJ_of_empty (fun b => by simp [emptyN, Treap.get_empty]), _,
    ghostJ_emptyN A0 env fold frozen opt hot,
    ⟨fun a s h => (nomatch h), fun a s h => by simp [emptyN, Treap.get_empty] at h⟩⟩

/-- **A `%fast` poke keeps `InvAr`**: the ghost table and `mono.cache` are emptied, or they and the needs a
`%dire` answers with are the same. -/
theorem invAr_fast (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    {st st' : StX M H} {r : Bool} {q : Noun} {p : Prod TM}
    (hI : InvAr (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st (Ovum.fast r q) = some (p, st')) :
    InvAr (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st' := by
  obtain ⟨hJ, hR, Q, hQ, hc⟩ := hI
  obtain ⟨Q', ⟨hT, hR'⟩, hk⟩ := ghost_fastL A0 env fold frozen (shapeSt_reg (M := M) (H := H)) hQ.tab hR hp
  refine ⟨fastKeepsJ A0 _ hJ hp, hR', Q', ghostJ_fast hQ hT (hk.imp id (fun h => ⟨h.1, h.2.1⟩)), ?_, ?_⟩
  · intro a s h
    rcases hk with rfl | ⟨rfl, he, -⟩
    · cases h
    · unfold ArN
      rw [he]
      exact hc.nary a s h
  · intro a s h
    rcases fast_needOf_tab A0 env fold frozen _ (shapeSt_reg (M := M) (H := H)) hp with h1 | ⟨h1, -, h2, -⟩
    · rw [h1] at h
      simp [dropCache, Treap.get_empty] at h
    · unfold ArN
      rw [h2]
      rw [h1] at h
      exact hc.mono a s h

end QRet
end SkaModel
end Formalization
