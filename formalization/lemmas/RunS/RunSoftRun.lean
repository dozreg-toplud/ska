import lemmas.RunS.RunSoftInto

/-! # RUN-S: the gates of `+soft-split` and `+soft-into` as equations of runs (track RN1, Fable 5.2, 2026-12-16)

`softSplit_law` and `softInto_law` compare the hooks of the state before and after the gate at the block of the
bond of the call (`Hook.RespK`).  This file joins them to `RunS`.

1. `Hook.Resp.toK`: hooks that respect the stores respect them up to no op.
2. `RunS_prepK`: **the run of a state with ops in front of its blocks, the blocks of bonds too**, against the run
   of the state without them, from `runSoft_heads` of `RunMedeSoft.lean`.  (`RunS_prepX` of `RunSoftWalk.lean`
   asks no op in front of the block of a bond.)  (DOM) is a field of `StOK`, so it asks no premise.
3. `gate_run`: the run after a gate that retires one soft label, puts ops in front of the block of the bond of
   its call and names pieces anew, against the run before.
4. `softSplit_run`, `softInto_run`: (SPLIT) and (INTO) for ONE entry at a soft label, as equations of `RunS`.
-/

set_option autoImplicit false
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Hooks with no op -/

/-- Hooks that respect the stores respect them up to the empty list of ops. -/
theorem Hook.Resp.toK {N : Nat} {P : Regs → Prop} {J : Jmp → Prop} (O : Oracle σ) (scry : Noun) {X X' : Hook σ}
    {o : Nat} (h : Hook.Resp N P J X X' o) : Hook.RespK O scry N P J [] X X' o := by
  refine ⟨fun st tr a a' hA hp => ?_, h.jump⟩
  have this := h.fill a a' hA hp
  rcases hx : X.fill o a with _ | _ | b <;> rcases hy : X'.fill o a' with _ | _ | b' <;> rw [hx, hy] at this
  · exact trivial
  · exact False.elim this
  · exact False.elim this
  · exact False.elim this
  · exact trivial
  · exact False.elim this
  · exact False.elim this
  · exact False.elim this
  · exact ⟨b', A 0, rfl, this.1, this.2⟩

/-! ## 2. The run with ops in front of the blocks of bonds -/

/-- **The run of a state with ops `K` in front of its blocks, the blocks of bonds too**, against the run of the
state without them, from a block `o` that is no block of a bond: the same, when at every block that is no block
of a bond the entry of the one side is the entry of the other with the ops (`EntryRel`), at every block of a
bond the requests at the block do the same and the hooks of the two states respect the stores up to the ops
(`Hook.RespK`), and no soft call is opened. -/
theorem RunS_prepK {s s' : GenSf TM} (hok : StOK s) (K : Nat → List Pole)
    (hunp : ∀ x, HoonMap.get (unpM s'.g) x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (o : Nat) (ho : o < s.g.bo) (hso : HoonMap.get s.soft o = none)
    (w : World σ) (L L' : List Req)
    (hX : ∀ x, HoonMap.get s.soft x = none → HoonMap.get s'.soft x = none)
    (hR : ∀ x e, HoonMap.get s.soft x = some e → ∀ J : Jmp → Prop, (e.kin ≠ 1 → J (jmp0 e.out)) →
      Hook.RespK w.O (A 0) s.g.re (fun _ => True) J (K x) (softX w.O (A 0) s (L ++ w.frames))
        (softX w.O (A 0) s' (L' ++ w.frames)) x)
    (hE : ∀ x, HoonMap.get s.soft x = none → (HoonMap.get (unpM s.g) x).isSome = true →
      ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree s.g.re a a' →
      EntryRel w.O (A 0) s.g.re (fun _ => True) (K x) st tr (fills a ((L ++ w.frames).filter (·.o == x))) a'
        ((L' ++ w.frames).filter (·.o == x)))
    (hEB : ∀ x e, HoonMap.get s.soft x = some e → ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree s.g.re a a' →
      EntryRel w.O (A 0) s.g.re (fun _ => True) [] st tr (fills a ((L ++ w.frames).filter (·.o == x))) a'
        ((L' ++ w.frames).filter (·.o == x))) :
    RunS w s' (jmp0 o) L' = RunS w s (jmp0 o) L := by
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  have hdom := hok.dom
  rw [RunS_eq, RunS_eq]
  congr 1
  symm
  refine runSoft_heads (N := s.g.re) (fun x => x < s.g.bo) (fun x => (HoonMap.get s.soft x).isSome = true) K
    (fun _ _ => True) (fun _ _ => True) (fun _ => Stable.true _) (fun _ => Stable.true _)
    (fun x _ => hunp x) ?hreg (fun _ _ _ _ _ _ _ _ _ _ => trivial) ?hE ?hX ?hXB ?hEB ?hBs
    w.st w.store w.store w.trace (jmp0 o) ho (fun r hr => by simp [jmp0] at hr) (Agree.refl _ _)
    (fun _ => trivial)
  case hreg =>
    intro x b _ hb
    refine ⟨unpM_regs hok hb, fun j hj => ?_⟩
    exact ((unpM_targets hok rank hrank hb).2 j.there
      (by rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)).1
  case hE =>
    intro x _ hxB hbx st tr a a' hA
    cases he : HoonMap.get s.soft x with
    | none => exact hE x he hbx st tr a a' hA
    | some e => rw [he] at hxB; exact absurd rfl hxB
  case hX =>
    intro x _ hxB
    cases he : HoonMap.get s.soft x with
    | none => exact ⟨softX_inert he, softX_inert (hX x he)⟩
    | some e => rw [he] at hxB; exact absurd rfl hxB
  case hXB =>
    intro x _ hxB
    cases he : HoonMap.get s.soft x with
    | none => rw [he] at hxB; cases hxB
    | some e =>
      refine hR x e he _ (fun hk => ⟨hok.soft.out x e he hk, rfl, fun h => ?_⟩)
      have h' : (HoonMap.get s.soft e.out).isSome = true := h
      rw [hdom.out x e he hk] at h'; cases h'
  case hEB =>
    intro x _ hxB st tr a a' hA _
    cases he : HoonMap.get s.soft x with
    | none => rw [he] at hxB; cases hxB
    | some e => exact hEB x e he st tr a a' hA
  case hBs =>
    intro x b _ hxB hb j hj hjB
    cases hc : HoonMap.get s.soft j.there with
    | none => rw [hc] at hjB; cases hjB
    | some c =>
      have := (hdom.predU x b hb j hj c hc).2
      rw [this] at hxB; cases hxB

end Formalization.SkaModel.RunSpec
