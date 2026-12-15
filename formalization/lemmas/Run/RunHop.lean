import lemmas.Run.RunBase

/-! # The law of an emitted hop block (track RN1, 2026-12-10)

`=^  o  gen  (emit ~ ~ %hop t)` is the first line of `+copy` (Hoon line 6329), of `+kerf` (5080), of `+split`
and `+into`, and the two blocks `yes` and `nuh` of the `%6` case under `%done` and `%pick` (4263, 4264) are made
by it.

* `StOK s`: the state emits code (`mode.gen` is `%run`, Hoon line 4415), every label and every jump target of
  its blocks is below `bo-gen`, the blocks do not jump in a circle, and the registers of the blocks and of `cond`
  are below `re-gen`.  The premise `stateOK` of the laws of `lemmas/Run` has the labels and the registers only;
  (RUN) is false without the rest (report of track RN1, section 4).
* `emitS`: the state after `+emit` of a block.
* `Run_emit_hop`: the run from the new block `o` is the requests at `o`, honoured on the store, then the run of
  the old state from the target, with the requests at `o` gone: a request at `o` that cannot be honoured is a
  crash with the trace of the world.
* `StOK_emit`: `StOK` after `+emit`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-- The state emits code; every label and every jump target of its blocks is below `bo-gen`; the blocks do not
jump in a circle; every register that a block defines or takes as a parameter and every proxy is below `re-gen`. -/
structure StOK (s : GenSf TM) : Prop where
  nodrop : s.g.drop = false
  lab : ∀ o b, HoonMap.get s.g.blocks o = some b → o < s.g.bo ∧ ∀ t ∈ finTargets b.fin, t < s.g.bo
  acyc : ∃ rank : Nat → Nat, ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ t ∈ finTargets b.fin, rank t < rank o
  defs : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ x ∈ b.par ++ Opt.blockDefs b, x < s.g.re
  cond : ∀ k e, HoonMap.get s.g.cond k = some e → k < s.g.re ∧ e.1 < s.g.re
  uses : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < s.g.re
  sofp : ∀ l p, HoonMap.get s.sofp l = some p → (HoonMap.get s.soft p.o).isSome = true

/-- With no soft call open no soft label is alive: a label names a part of an open call. -/
theorem StOK.noLabel {s : GenSf TM} (h : StOK s) (hsf : softFree s = true) : NoLabel s := by
  intro o
  cases hg : HoonMap.get s.sofp o with
  | none => rfl
  | some p =>
    have := h.sofp o p hg
    rw [get_soft_of_softFree hsf] at this
    cases this

/-- The state after `+emit` of the block `b` (in a state that emits code). -/
def emitS (s : GenSf TM) (b : Blob) : GenSf TM :=
  ⟨{ s.g with bo := s.g.bo + 1, blocks := HoonMap.put s.g.blocks s.g.bo b }, s.soft, s.sofp⟩

/-- `+emit` in a state that emits code. -/
theorem emit_eq (s : GenSf TM) (b : Blob) (h : s.g.drop = false) :
    liftS (emit b) s = some (s.g.bo, emitS s b) := by
  simp [liftS, emit, oo, emir, emitS, h, bind, StateT.bind, pure, StateT.pure]

theorem finTargets_renFin (u : Nat → Nat) (f : Termin) : finTargets (renFin u f) = finTargets f := by
  cases f <;> rfl

/-- The open code below `bo-gen` is closed under its jumps, and keeps its labels below `bo-gen`. -/
theorem unpM_closed {s : GenSf TM} (h : StOK s) (o : Nat) (b : Blob) (ho : o < s.g.bo)
    (hb : HoonMap.get (unpM s.g) o = some b) : ∀ t ∈ finTargets b.fin, t < s.g.bo := by
  rw [get_unpM] at hb
  cases hg : HoonMap.get s.g.blocks o with
  | none => rw [hg] at hb; cases hb
  | some b0 =>
    rw [hg] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    rw [← hb]
    simp only [renBlob, finTargets_renFin]
    exact (h.lab o b0 hg).2

/-- The open code of the state after `+emit` is the old one below `bo-gen`. -/
theorem get_unpM_emitS (s : GenSf TM) (b : Blob) (o : Nat) :
    HoonMap.get (unpM (emitS s b).g) o =
      if o = s.g.bo then some (renBlob (unproxy s.g.cond) b) else HoonMap.get (unpM s.g) o := by
  rw [get_unpM, get_unpM]
  simp only [emitS, HoonMap.get_put]
  split <;> rfl

theorem softFree_emitS (s : GenSf TM) (b : Blob) : softFree (emitS s b) = softFree s := rfl

theorem le_sum_map (f : Nat → Nat) : ∀ (l : List Nat) (t : Nat), t ∈ l → f t ≤ (l.map f).sum
  | [], _, h => by cases h
  | a :: l, t, h => by
    simp only [List.map_cons, List.sum_cons]
    cases h with
    | head => omega
    | tail _ h => have := le_sum_map f l t h; omega

/-- `StOK` after `+emit` of a block whose jumps go below `bo-gen` and whose registers are below `re-gen`. -/
theorem StOK_emit {s : GenSf TM} (h : StOK s) (b : Blob) (hb : ∀ t ∈ finTargets b.fin, t < s.g.bo)
    (hd : ∀ x ∈ b.par ++ Opt.blockDefs b, x < s.g.re)
    (hu : ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < s.g.re) : StOK (emitS s b) := by
  obtain ⟨rank, hrank⟩ := h.acyc
  refine ⟨h.nodrop, ?_, ⟨fun x => if x = s.g.bo then ((finTargets b.fin).map rank).sum + 1 else rank x, ?_⟩, ?_, h.cond, ?_,
    h.sofp⟩
  rotate_right
  · intro o b' hg
    simp only [emitS, HoonMap.get_put] at hg
    split at hg
    · simp only [Option.some.injEq] at hg
      rw [← hg]; exact hu
    · exact h.uses o b' hg
  · intro o b' hg
    simp only [emitS, HoonMap.get_put] at hg
    show o < s.g.bo + 1 ∧ ∀ t ∈ finTargets b'.fin, t < s.g.bo + 1
    split at hg
    · rename_i ho
      simp only [Option.some.injEq] at hg
      rw [← hg]
      exact ⟨by omega, fun t ht => by have := hb t ht; omega⟩
    · have := h.lab o b' hg
      exact ⟨by omega, fun t ht => by have := this.2 t ht; omega⟩
  · intro o b' hg t ht
    simp only [emitS, HoonMap.get_put] at hg
    split at hg
    · rename_i ho
      simp only [Option.some.injEq] at hg
      subst hg
      have h1 : t ≠ s.g.bo := Nat.ne_of_lt (hb t ht)
      have h2 := le_sum_map rank _ t ht
      simp only [h1, ho, if_true, if_false]
      omega
    · rename_i ho
      have h1 : t ≠ s.g.bo := Nat.ne_of_lt ((h.lab o b' hg).2 t ht)
      simp only [h1, ho, if_false]
      exact hrank o b' hg t ht
  · intro o b' hg
    simp only [emitS, HoonMap.get_put] at hg
    split at hg
    · simp only [Option.some.injEq] at hg
      rw [← hg]; exact hd
    · exact h.defs o b' hg

/-- **The law of an emitted hop block.**  With no soft call open: the run from the new block is the requests at
it, honoured on the store, then the run of the old state from the target of the hop. -/
theorem Run_emit_hop (s : GenSf TM) (t : Jmp) (hok : StOK s) (hsf : softFree s = true) (ht : t.there < s.g.bo)
    (w : World σ) (rq : List Req) :
    Run w (emitS s ⟨[], [], Termin.hop t⟩) (jmp0 s.g.bo) rq =
      match ((rq ++ w.frames).filter (·.o == s.g.bo)).foldlM fillReq w.store with
      | Option.none => some (Tone.two w.trace)
      | some regs2 => Run { w with store := regs2 } s (renJmp (unproxy s.g.cond) t) rq := by
  rw [Run_softFree _ (emitS s ⟨[], [], Termin.hop t⟩) _ _ (by rw [softFree_emitS]; exact hsf) (hok.noLabel hsf), runFrom_eq]
  have hget : HoonMap.get (unpM (emitS s ⟨[], [], Termin.hop t⟩).g) (jmp0 s.g.bo).there =
      some ⟨[], [], Termin.hop (renJmp (unproxy s.g.cond) t)⟩ := by
    rw [get_unpM_emitS]; simp [jmp0, renBlob, renFin]
  rw [hget]
  simp only [Option.bind_some]
  have hstep : blockStep w.O (A 0) ⟨[], [], Termin.hop (renJmp (unproxy s.g.cond) t)⟩
      ((rq ++ w.frames).filter (·.o == (jmp0 s.g.bo).there)) w.st w.store w.trace (jmp0 s.g.bo) =
      match ((rq ++ w.frames).filter (·.o == s.g.bo)).foldlM fillReq w.store with
      | Option.none => some (.inl (Tone.two w.trace, w.st))
      | some regs2 => some (.inr (w.st, regs2, w.trace, renJmp (unproxy s.g.cond) t)) := by
    simp only [blockStep, jmp0, evalPass, evalPassLoop, List.all_nil, if_true, Option.bind_some]
    cases List.foldlM fillReq w.store ((rq ++ w.frames).filter (·.o == s.g.bo)) with
    | none => rfl
    | some regs2 => rfl
  rw [hstep]
  cases hf : List.foldlM fillReq w.store ((rq ++ w.frames).filter (·.o == s.g.bo)) with
  | none => rfl
  | some regs2 =>
    simp only [Option.bind_some, runCont]
    rw [Run_softFree _ _ _ _ hsf (hok.noLabel hsf)]
    congr 1
    exact runFrom_frame (fun o => o < s.g.bo)
      (fun o ho => by rw [get_unpM_emitS]; simp [Nat.ne_of_lt ho])
      (fun _ _ _ => rfl)
      (fun o b ho hb => unpM_closed hok o b ho hb)
      w.st regs2 w.trace _ ht

end Formalization.SkaModel.RunSpec
