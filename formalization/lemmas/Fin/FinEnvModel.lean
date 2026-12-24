import lemmas.Fin.FinEnvRead

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `RdHyp` is not empty at a table with a call (track FIN, run nine, 2026-12-20)

`RdHyp T` (`FinEnvRead.lean`) asks (SURE-OF) of `+run` and of `+run-shape` at EVERY state of the driver under the
invariants `StOK`, `ReadOK`, `EnvOK`, `SureRead`, which is more than a run reaches, and until this run it had
neither a model nor an execution at an unreached state.

**Executed first** (report, section 55; scratch `fin/rd/`): on the table of the tie (39 bells of the Hoon, the 77
compiles of the model driver) the state of every compile was perturbed inside the hypotheses (the need of a
callee in `map-local`, `top` or `nary.cache` shrunk, grown, mirrored, replaced; an entry of `sure.cache` weakened
or replaced by the strongest one that is true on the pool), the compile run there by `sweepRes` (both modes) and
by `memberRes`, and the `.sur` it gives tested on the pool: 0 false.

**The model here** is the smallest table with a call: one bell `bL` whose formula `[2 [0 1] [0 1]]` runs on the
subject that is the formula itself (the sock knows the whole subject), so the bell calls itself and is its own
recursive SCC.  The bell NEVER RETURNS (`nommF_loop`), so (SURE-OF) asks nothing of `.sur` at this table:
`rdHyp_model` shows that the five hypotheses of `RdHyp` are not contradictory at a table with a direct call in a
recursive SCC; it does NOT show a table where `.sur` claims a cell.  That side stands on the execution alone
until the law of `+run-shape` is proved. -/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-- The formula `[2 [0 1] [0 1]]`: on the subject that is the formula itself it calls itself. -/
def folL : Noun := C (A 2) (C (C (A 0) (A 1)) (C (A 0) (A 1)))

/-- The bell of the loop: the sock knows the whole subject, the formula `folL`. -/
def bL : Bell := ⟨Sock.mk Cape.yes folL, folL⟩

/-- Its nomm: a direct call of the bell itself. -/
def nmL : Nomm := Nomm.n2 (Nomm.n0 1) (Nomm.n0 1) (some (bL, Option.none))

def codeL : Bell → Option Nomm := fun b => if b = bL then some nmL else Option.none

/-- The table of the loop: one bell, not pure, no jet; the bell calls itself. -/
def tabL : Tab := ⟨codeL, codeL, fun _ => some false, fun _ => Option.none, fun _ => Option.none,
  fun b => if b = bL then [bL] else []⟩

/-- **The bell of the loop returns at no fuel.** -/
theorem nommF_loop : ∀ (m : Nat) (t : Trace) (x : Noun), nommF libT (A 0) codeL m t x nmL = Option.none
  | 0, _, _ => rfl
  | m + 1, t, x => by
    have ih := nommF_loop m t x
    cases m with
    | zero => rfl
    | succ k =>
      have h0 : nommF libT (A 0) codeL (k + 1) t x (Nomm.n0 1) = some (Tone.zero x) := by
        simp [nommF, nommStep, slot?_one]
      show nommStep libT (A 0) codeL (nommF libT (A 0) codeL (k + 1)) (minkF libT (A 0) (k + 1)) t x nmL
        = Option.none
      simp only [nmL, nommStep]
      rw [h0]
      simp only [tbind]
      have hc : codeL bL = some nmL := by simp [codeL]
      rw [hc]
      exact ih

/-- (SURE-READ) of any sure need at the table of the loop: no run of a bell returns. -/
theorem sureReadAt_loop (b : Bell) (sur : NeedOrd) : SureReadAt tabL.code b sur := by
  intro nb hcb x _ z a _ _ m t r hr
  have hcb' : (if b = bL then some nmL else Option.none) = some nb := hcb
  have hb : b = bL ∧ nb = nmL := by
    by_cases e : b = bL
    · rw [if_pos e] at hcb'; cases hcb'; exact ⟨e, rfl⟩
    · rw [if_neg e] at hcb'; cases hcb'
  obtain ⟨rfl, rfl⟩ := hb
  have := nommF_loop m t x
  rw [show tabL.code = codeL from rfl] at hr
  rw [this] at hr
  cases hr

/-- **`RdHyp` has a model at a table with a direct call in a recursive SCC.** -/
theorem rdHyp_model : RdHyp tabL where
  hot := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  norm := by
    intro b nb h
    have hb : b = bL := by
      by_cases e : b = bL
      · exact e
      · have h' : (if b = bL then some nmL else Option.none) = some nb := h
        rw [if_neg e] at h'; cases h'
    subst hb
    rfl
  pure := by
    intro b nb h
    rcases h with h | h
    · cases h
    · cases h
  done := fun _ _ _ b _ r _ _ _ _ _ _ _ _ => sureReadAt_loop b r.sur
  sweep := fun _ _ _ _ b _ _ r _ _ _ _ _ _ => sureReadAt_loop b r.sur

/-- With it, (ENV) at every compile of a run of the driver on the table of the loop, with no hypothesis of
`RdHyp` (the totality track's statics of the table and of the list stand as in `env_of_run`). -/
theorem env_of_run_loop {fuel : Nat} {l : List (List Bell × List Bell)} {c : Cache} {log : List Ev}
    (ht : Total.TabOK tabL) (hsame : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2)
    (hmb : ∀ so, so ∈ l → Total.Members tabL so.2) (hord : Total.ListOrder tabL l (fun _ => False))
    (h : compileAll tabL fuel l ⟨[], []⟩ [] = some (c, log)) :
    ∀ e ∈ log, EnvOK (e.env tabL) (sndOf tabL.code) tabL.code ∧ SureRead (e.env tabL) tabL.code :=
  env_of_run (gul := A 0) rdHyp_model ht hsame hmb hord h

end Drv
end Formalization.SkaModel.RunSpec
