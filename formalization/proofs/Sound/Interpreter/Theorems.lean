import proofs.Sound.Interpreter.Steps
import proofs.Sound.Interpreter.MinkTrace

/-!
# The interpreter agrees with `+mink`, given the contract

From `Sound` alone (and, for the forward direction, `FullAnswers`):

* `interp_fwd_at`: the interpreter's oracle with `L` levels of calls answers
  every n-ary call that `+mink` runs with less than `L / 2` fuel, and every
  call by subject and indirect call that it runs with less than `(L + 1) / 2`,
  as `+mink` does: two levels per fuel, since n-ary code may call its bell by
  subject at the fuel of the whole run (`BellContractAt`).  `interp_fwd_of_at`:
  with `2 * k` levels, every call and indirect call below `k`.
* `interp_bwd`: whatever the interpreter's oracle answers, `+mink` returns.
* `top_of_nock`, `run_of_mock`, `mock_of_run`: the model-level versions of the statements of
  `core/Statement.lean`, and `top_of_nock_reach`, `run_of_mock_reach`, `mock_of_run_reach`
  over every state the compiler can reach.
-/

namespace Formalization
namespace SkaModel

open Nock

section
variable {Map : Type → Type} [HoonMap Map] {σ : Type}

/-! ## Entering a function -/

theorem execBlob_par {lib : Lib} {O : Oracle σ} {c : Straight Map} {scry : Noun} {st : σ}
    {regs : Map (Option Noun)} {t : Trace} {b : Blob} (hpar : b.par ≠ []) :
    execBlob lib O c scry st regs t b [] = none := by
  rw [execBlob]
  have : ([] : List (Option Nat)) ≠ [] ∨ b.par ≠ [] := Or.inr hpar
  rw [ite_eq_left this]
  simp [evalPass, evalPassLoop, hpar]

/-- `+eval-top` on a formula that is a cell, once the compiler answered: the
checks of `+eval-top`, then the code entered as a function of one argument. -/
theorem topBody_cell {lib : Lib} {poke : σ → Ovum → Option (Prod Map × σ)} {O : Oracle σ}
    {k : Nat} {st st1 : σ} {s f₁ f₂ scry : Noun} {b : Bell} {c : Straight Map} {new : Noun}
    (hb : isBare (C f₁ f₂) = false)
    (hp : poke st (Ovum.full s (C f₁ f₂)) = some (Prod.ir b c new, st1))
    (hn : c.nargs = 1) (hneed : c.need = NeedOrd.this) :
    topBody lib poke O k st s (C f₁ f₂) scry = execEntry lib O st1 c [s] [] scry := by
  simp only [topBody, hb, Bool.false_eq_true, ite_false, hp, Option.bind_some, hn, hneed, and_self,
    ite_true, execEntry]
  cases HoonMap.get c.blocks 0 with
  | none => rfl
  | some blk =>
    simp only [Option.bind_some]
    by_cases hpar : blk.par = []
    · rw [ite_eq_left hpar]
    · rw [ite_eq_right hpar, execBlob_par hpar]

theorem topBody_cell_inv {lib : Lib} {poke : σ → Ovum → Option (Prod Map × σ)} {O : Oracle σ}
    {k : Nat} {st : σ} {s f₁ f₂ scry : Noun} {x : Tone × σ} (hb : isBare (C f₁ f₂) = false)
    (h : topBody lib poke O k st s (C f₁ f₂) scry = some x) :
    ∃ b c new st1, poke st (Ovum.full s (C f₁ f₂)) = some (Prod.ir b c new, st1) ∧
      c.nargs = 1 ∧ c.need = NeedOrd.this ∧ execEntry lib O st1 c [s] [] scry = some x := by
  simp only [topBody, hb, Bool.false_eq_true, ite_false, Option.bind_eq_some_iff] at h
  obtain ⟨⟨p, st1⟩, hp, h⟩ := h
  cases p with
  | nil => simp at h
  | drop _ => simp at h
  | ir b c new =>
    simp only at h
    by_cases hc : c.nargs = 1 ∧ c.need = NeedOrd.this
    · refine ⟨b, c, new, st1, hp, hc.1, hc.2, ?_⟩
      rw [← topBody_cell (k := k) hb hp hc.1 hc.2]
      simp only [topBody, hb, Bool.false_eq_true, ite_false, hp, Option.bind_some, hc.1, hc.2,
        and_self, ite_true]
      rw [ite_eq_left hc] at h
      exact h
    · rw [ite_eq_right hc] at h; simp at h

theorem minkF_atom (lib : Lib) (gul : Noun) (j : Nat) (t : Trace) (u : Noun) (a : Nat)
    {r : Tone} (h : minkF lib gul j t u (A a) = some r) : r = Tone.two t := by
  cases j with
  | zero => simp [minkF] at h
  | succ j => simp [minkF, minkStep] at h; exact h.symm

/-! ## Weakening the oracle specifications -/

theorem OracleBwd.weaken {lib : Lib} {Inv Inv' : σ → Prop} {ν : σ → Needs} {O : Oracle σ}
    (h : OracleBwd lib Inv ν O) (hI : ∀ x, Inv' x → Inv x) : OracleBwd lib Inv' ν O :=
  ⟨fun st b m vals ti gul ton st' hst => h.call st b m vals ti gul ton st' (hI _ hst),
   fun st u f gul ton st' hst => h.nok st u f gul ton st' (hI _ hst)⟩

theorem argsFor_some {N : Needs} {b : Bell} {m : Bool} {s : Noun} {vals : List Noun}
    (h : argsFor N b m s = some vals) :
    ∃ nd, N b m = some nd ∧ (if m then some [s] else split nd s) = some vals := by
  simp only [argsFor, Option.bind_eq_some_iff] at h
  exact h

/-! ## The forward direction -/

theorem Forall2.refl_of {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, (∀ x ∈ l, R x x) → Forall2 R l l
  | [], _ => Forall2.nil
  | x :: _, h => Forall2.cons (h x (List.mem_cons_self ..))
      (Forall2.refl_of fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- A tone of `+mink` from `~` stands for itself: its frames are all ones that
the interpreter keeps too. -/
theorem toneRel_mink_self (lib : Lib) (N : Needs) {gul : Noun} {n : Nat} {s f : Noun} {r : Tone}
    (h : minkF lib gul n [] s f = some r) : ToneRel lib N r r := by
  have hg := minkF_good lib gul n [] s f r h
  cases r with
  | zero p => exact ToneRel.zero p
  | one p => exact ToneRel.one p
  | two tr =>
    refine ToneRel.two (Forall2.refl_of fun fr hfr => ?_)
    rcases hg tr rfl fr hfr with hs | hm
    · exact FrameRel.same hs
    · cases hm

/-- **The interpreter answers what `+mink` computes, two levels per fuel**.  With `L` levels of calls, it answers the n-ary calls that `+mink` runs with less than
`L / 2` fuel, and the calls by subject and the indirect calls that it runs with less than
`L / 2 + L % 2 = (L + 1) / 2` (the oracle at `L / 2` with slack `L % 2`).  A call by subject at `j`
runs code by subject, which asks the oracle at `j` with slack `slackOf true = 0`; an n-ary call at `j`
runs n-ary code, which asks it at `j` with slack `slackOf false = 1` (its fall): both are met one
level down. -/
theorem interp_fwd_at (lib : Lib) {poke : σ → Ovum → Option (Prod Map × σ)} {rets tab : σ → RetsOf}
    {InvC : σ → Prop} (hS : Sound lib poke rets tab InvC) (hF : FullAnswers poke InvC) :
    ∀ L, OracleFwdAt lib InvC (needOf poke) (interp lib poke rets L) (L / 2) (L % 2) := by
  intro L
  induction L with
  | zero => exact ⟨fun _ _ m _ _ _ _ _ _ _ _ hj => by cases m <;> simp at hj,
                   fun _ _ _ _ j _ _ hj hmink => by
                     have hj0 : j = 0 := by rcases hj with hj | ⟨-, hj⟩ <;> omega
                     subst hj0
                     cases hmink⟩
  | succ L ih =>
    constructor
    · intro st b m vals ti tm gul s j r hI hj hfit hargs htr hmink
      obtain ⟨nd, hnd, hvals⟩ := argsFor_some hargs
      obtain ⟨b', c, new, st1, hp, hneed⟩ := needOf_some hnd
      obtain ⟨b'', c', new', hpeq, hbc⟩ := hS.dire_code _ _ _ _ _ hI hp
      cases hpeq
      obtain ⟨hI1, hle1⟩ := hS.dire _ _ _ _ _ hI hp
      rw [← hneed] at hvals
      obtain ⟨hfwd, -⟩ := hbc s hfit vals hvals
      have hF' : OracleFwdAt lib (fun x => InvC x ∧ needOf poke st1 ≤ needOf poke x ∧ RetsOf.le (tab st1) (tab x)) (needOf poke)
          (interp lib poke rets L) j (slackOf m) :=
        ih.weaken (fun _ hx => hx.1) (by cases m <;> simp [slackOf] at hj ⊢ <;> omega)
          (by cases m <;> simp [slackOf] at hj ⊢ <;> omega)
      obtain ⟨ton, st', hrun, hrel⟩ :=
        hfwd σ (fun x => InvC x ∧ needOf poke st1 ≤ needOf poke x ∧ RetsOf.le (tab st1) (tab x)) (needOf poke)
          (interp lib poke rets L) j gul ti tm r (fun _ hx => hx.2.1)
            ((interp_oracleRets lib hS.toPokeSteps _ _).weaken (fun _ hx => ⟨hx.1, hx.2.2⟩) (RetsOf.le_refl _))
            (interp_steps_at lib hS.toPokeSteps _ _ _) hF' hmink st1
          ⟨hI1, Needs.le_refl _, RetsOf.le_refl _⟩ (htr.imp fun _ _ => FrameRel.mono hle1)
      refine ⟨ton, st', ?_, hrel⟩
      simp only [interp, callBody, hp, Option.bind_some]
      exact hrun
    · intro st u f gul j r hI hj hmink
      cases f with
      | atom a =>
        rw [minkF_atom lib gul j [] u a hmink]
        exact ⟨Tone.two [], st, rfl, ToneRel.two Forall2.nil⟩
      | cell f₁ f₂ =>
        cases hb : isBare (C f₁ f₂) with
        | true =>
          have hjL : j ≤ L := by rcases hj with hj | ⟨-, hj⟩ <;> omega
          have hm := minkF_le lib gul hjL _ _ _ _ hmink
          refine ⟨r, st, ?_, toneRel_mink_self lib _ hmink⟩
          simp [interp, topBody, hb, hm]
        | false =>
        replace hj : j < (L + 1) / 2 + (L + 1) % 2 := by
          rcases hj with hj | ⟨hb', -⟩
          · exact hj
          · rw [hb] at hb'; cases hb'
        obtain ⟨⟨p, st1⟩, hp⟩ := hF st u f₁ f₂ hI
        obtain ⟨b, c, new, hpeq, hn, hneed, hfwd, -⟩ := hS.full_code _ _ _ _ _ hI hp
        cases hpeq
        obtain ⟨hI1, -⟩ := hS.full _ _ _ _ _ hI hp
        obtain ⟨ton, st', hrun, hrel⟩ :=
          hfwd σ (fun x => InvC x ∧ needOf poke st1 ≤ needOf poke x ∧ RetsOf.le (tab st1) (tab x)) (needOf poke)
            (interp lib poke rets L) j gul [] [] r (fun _ hx => hx.2.1)
            ((interp_oracleRets lib hS.toPokeSteps _ _).weaken (fun _ hx => ⟨hx.1, hx.2.2⟩) (RetsOf.le_refl _))
            (interp_steps_at lib hS.toPokeSteps _ _ _)
            (ih.weaken (fun _ hx => hx.1) (show j ≤ L / 2 by omega) (show j + 0 ≤ L / 2 + L % 2 by omega))
            hmink st1 ⟨hI1, Needs.le_refl _, RetsOf.le_refl _⟩ Forall2.nil
        refine ⟨ton, st', ?_, hrel⟩
        simp only [interp]
        rw [topBody_cell hb hp hn hneed]
        exact hrun

/-- **The interpreter answers what `+mink` computes.**  With `2 * k` levels of calls, it answers
every call and indirect call that `+mink` runs with less than `k` fuel, as `+mink` does
(`interp_fwd_at` at `2 * k`). -/
theorem interp_fwd_of_at (lib : Lib) {poke : σ → Ovum → Option (Prod Map × σ)} {rets tab : σ → RetsOf}
    {InvC : σ → Prop} (hS : Sound lib poke rets tab InvC) (hF : FullAnswers poke InvC) (k : Nat) :
    OracleFwd lib InvC (needOf poke) (interp lib poke rets (2 * k)) k := by
  have h := interp_fwd_at lib hS hF (2 * k)
  have e1 : 2 * k / 2 = k := by omega
  have e2 : 2 * k % 2 = 0 := by omega
  rw [e1, e2] at h
  exact h

/-! ## The backward direction -/

/-- **What the interpreter answers, `+mink` computes.** -/
theorem interp_bwd (lib : Lib) {poke : σ → Ovum → Option (Prod Map × σ)} {rets tab : σ → RetsOf}
    {InvC : σ → Prop} (hS : Sound lib poke rets tab InvC) :
    ∀ k, OracleBwd lib InvC (needOf poke) (interp lib poke rets k) := by
  intro k
  induction k with
  | zero => exact ⟨fun _ _ _ _ _ _ _ _ _ h => by simp [interp] at h,
                   fun _ _ _ _ _ _ _ h => by simp [interp] at h⟩
  | succ k ih =>
    constructor
    · intro st b m vals ti gul ton st' hI h s tm hfit hargs htr
      simp only [interp, callBody, Option.bind_eq_some_iff] at h
      obtain ⟨⟨p, st1⟩, hp, h⟩ := h
      cases p with
      | nil => simp at h
      | drop _ => simp at h
      | ir b' c new =>
        simp only at h
        obtain ⟨b'', c', new', hpeq, hbc⟩ := hS.dire_code _ _ _ _ _ hI hp
        cases hpeq
        obtain ⟨hI1, hle1⟩ := hS.dire _ _ _ _ _ hI hp
        obtain ⟨nd, hnd, hvals⟩ := argsFor_some hargs
        rw [needOf_of_poke hp] at hnd
        cases hnd
        obtain ⟨-, hbwd⟩ := hbc s hfit vals hvals
        exact hbwd σ (fun x => InvC x ∧ needOf poke st1 ≤ needOf poke x ∧ RetsOf.le (tab st1) (tab x)) (needOf poke)
          (interp lib poke rets k) gul ti tm (fun _ hx => hx.2.1)
            ((interp_oracleRets lib hS.toPokeSteps _ _).weaken (fun _ hx => ⟨hx.1, hx.2.2⟩) (RetsOf.le_refl _))
            (interp_steps_at lib hS.toPokeSteps _ _ _)
          (ih.weaken fun _ hx => hx.1) st1 ton st' ⟨hI1, Needs.le_refl _, RetsOf.le_refl _⟩
          (htr.imp fun _ _ => FrameRel.mono hle1) h
    · intro st u f gul ton st' hI h
      cases f with
      | atom a =>
        simp only [interp, topBody, Option.some.injEq] at h
        cases h
        exact ⟨Tone.two [], ⟨1, rfl⟩, ToneRel.two Forall2.nil⟩
      | cell f₁ f₂ =>
        cases hb : isBare (C f₁ f₂) with
        | true =>
          simp only [interp, topBody, hb, ite_true, Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨r, hr, rfl, rfl⟩ := h
          exact ⟨r, ⟨k, hr⟩, toneRel_mink_self lib _ hr⟩
        | false =>
        obtain ⟨b, c, new, st1, hp, hn, hneed, h⟩ := topBody_cell_inv hb h
        obtain ⟨b', c', new', hpeq, -, -, -, hbwd⟩ := hS.full_code _ _ _ _ _ hI hp
        cases hpeq
        obtain ⟨hI1, -⟩ := hS.full _ _ _ _ _ hI hp
        exact hbwd σ (fun x => InvC x ∧ needOf poke st1 ≤ needOf poke x ∧ RetsOf.le (tab st1) (tab x)) (needOf poke)
          (interp lib poke rets k) gul [] [] (fun _ hx => hx.2.1)
            ((interp_oracleRets lib hS.toPokeSteps _ _).weaken (fun _ hx => ⟨hx.1, hx.2.2⟩) (RetsOf.le_refl _))
            (interp_steps_at lib hS.toPokeSteps _ _ _)
          (ih.weaken fun _ hx => hx.1) st1 ton st' ⟨hI1, Needs.le_refl _, RetsOf.le_refl _⟩ Forall2.nil h

end

end SkaModel
end Formalization
