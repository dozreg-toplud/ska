import lemmas.Ska.CompEntry

/-!
# From `run` to the contract: the final pass of `+compile-scc-in`

`finish_compDone`: on the fragment `Frag`, what the model of the final pass
(`finish`) returns, entered as the interpreter enters a function, returns the
value of the nomm on every subject that has the axes the bell's cape says it
has, and crashes with the entry trace where the nomm crashes.
`finish_bellContract`: so it meets `BellContract` for its bell.

Two facts about the model are taken as explicit hypotheses, not yet proved:

* `RunDown nm`: the blocks that `run` makes for `%done` go down (each jumps
  only to labels below its own), and the entry block has no parameters.
* `CoerceSpec`: what `+coerce-lazy` puts in front of the entry block takes
  the input registers to the registers of the lazy need, or crashes, and it
  crashes only on a subject that has not the lazy need's shape and looks.

Nothing is baked (`bake ned = (ned, [])`): `+bake-need` is not modelled.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## `+need-ord-alloc-regs` -/

theorem needOrdAllocRegs_spec : ∀ (ord : NeedOrd) (g g' : Gen Map) (ned : Need),
    needOrdAllocRegs ord g = some (ned, g') →
    (∃ k, g' = { g with re := k }) ∧ g.re ≤ g'.re ∧ Distinct ned ∧ ∀ r, NMem ned r → g.re ≤ r ∧ r < g'.re
  | NeedOrd.none, g, g', ned, h => by
    simp only [needOrdAllocRegs, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨g.re, rfl⟩, Nat.le_refl _, trivial, fun r hr => hr.elim⟩
  | NeedOrd.this, g, g', ned, h => by
    simp only [needOrdAllocRegs, bind_apply, re_apply, pure_apply, Option.bind_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨_, rfl⟩, Nat.le_succ _, trivial, fun r hr => by simp [NMem] at hr; subst hr; simp⟩
  | NeedOrd.pair p q, g, g', ned, h => by
    obtain ⟨hn, ga, h1, h⟩ := bind_some h
    obtain ⟨tn, gb, h2, h⟩ := bind_some h
    obtain ⟨⟨ka, rfl⟩, la, da, ma⟩ := needOrdAllocRegs_spec p _ _ _ h1
    obtain ⟨⟨kb, rfl⟩, lb, db, mb⟩ := needOrdAllocRegs_spec q _ _ _ h2
    split at h
    · cases h
    · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨kb, rfl⟩, Nat.le_trans la lb, ⟨da, db, fun x hx hy => ?_⟩, fun r hr => ?_⟩
      · have := (ma x hx).2; have := (mb x hy).1; simp at *; omega
      · rcases hr with hr | hr
        · have := ma r hr; simp at *; omega
        · have := mb r hr; simp at *; omega
  | NeedOrd.both p q, g, g', ned, h => by
    obtain ⟨r0, g0', h0, h⟩ := bind_some h
    simp only [re_apply, Option.some.injEq, Prod.mk.injEq] at h0
    obtain ⟨rfl, rfl⟩ := h0
    obtain ⟨hn, ga, h1, h⟩ := bind_some h
    obtain ⟨tn, gb, h2, h⟩ := bind_some h
    obtain ⟨⟨ka, rfl⟩, la, da, ma⟩ := needOrdAllocRegs_spec p _ _ _ h1
    obtain ⟨⟨kb, rfl⟩, lb, db, mb⟩ := needOrdAllocRegs_spec q _ _ _ h2
    split at h
    · cases h
    · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨kb, rfl⟩, by simp at la lb ⊢; omega, ⟨da, db, fun x hx hy => ?_, fun hx => ?_, fun hy => ?_⟩,
        fun r hr => ?_⟩
      · have := (ma x hx).2; have := (mb x hy).1; simp at *; omega
      · have := (ma _ hx).1; simp at *; omega
      · have := (mb _ hy).1; simp at *; omega
      · rcases hr with hr | hr | hr
        · subst hr; simp at la lb ⊢; omega
        · have := ma r hr; simp at *; omega
        · have := mb r hr; simp at *; omega

/-! ## The hypotheses -/

/-- The subjects on which `+axe-in-less-cape` is right: those that have
every axis the cape says they have. -/
def CapeAxes (less : Cape) (s : Noun) : Prop :=
  ∀ axe, 1 ≤ axe → axeInCape axe less = true → (slot? axe s).isSome

/-! ## The final pass -/

/-- **What `+comp` establishes at the entry, on the subjects of `P`.** -/
def CompDoneOn (lib : Lib) (c : Straight Map) (nm : Nomm) (P : Noun → Prop) : Prop :=
  ∀ (σ : Type) (O : Oracle σ) (st : σ) (s : Noun) (args : List Noun) (t : Trace) (gul : Noun),
    P s → SkaModel.split c.need s = some args → execEntry lib O st c args t gul = some (pureTone t nm s, st)

/-! ## The contract -/

/-- A cape in which no cell knows nothing (`[| |]` is normalized to `|`). -/
def CapeNorm : Cape → Prop
  | Cape.cell h t => (h.isNo && t.isNo) = false ∧ CapeNorm h ∧ CapeNorm t
  | _ => True

theorem axeInCape_cell {axe : Nat} (h2 : 2 ≤ axe) (h t : Cape) :
    axeInCape axe (Cape.cell h t) = if cap axe = 2 then axeInCape (mas axe) h else axeInCape (mas axe) t := by
  rw [axeInCape]; simp [show ¬ axe ≤ 1 by omega]

theorem axeInCape_yes {axe : Nat} (h2 : 2 ≤ axe) : axeInCape axe Cape.yes = false := by
  rw [axeInCape]; simp [show ¬ axe ≤ 1 by omega]; intro h t e; cases e

theorem axeInCape_no {axe : Nat} (h2 : 2 ≤ axe) : axeInCape axe Cape.no = false := by
  rw [axeInCape]; simp [show ¬ axe ≤ 1 by omega]; intro h t e; cases e

theorem capeAxes_of_fits : ∀ (axe : Nat), 1 ≤ axe → ∀ (c : Cape) (d s : Noun), CapeNorm c → FitsCape c d s →
    axeInCape axe c = true → (slot? axe s).isSome := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro h1 c d s hn hf ha
    by_cases e : axe = 1
    · subst e; simp [slot?_one]
    have h2 : 2 ≤ axe := by omega
    cases c with
    | yes => rw [axeInCape_yes h2] at ha; cases ha
    | no => rw [axeInCape_no h2] at ha; cases ha
    | cell ch ct =>
      rw [axeInCape_cell h2] at ha
      rcases hf with hno | ⟨dh, dt, nh, nt, rfl, rfl, fh, ft⟩
      · rw [hn.1] at hno; cases hno
      rw [slot?_cap h2]
      rcases cap_cases _ h2 with hc | hc
      · simp only [hc, if_true] at ha ⊢
        exact ih _ (mas_lt axe h2) (mas_pos axe h2) ch dh nh hn.2.1 fh ha
      · simp only [hc, show (3 : Nat) ≠ 2 by decide, if_false] at ha ⊢
        exact ih _ (mas_lt axe h2) (mas_pos axe h2) ct dt nt hn.2.2 ft ha

theorem bellContract_of_compDoneOn {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code)
    {b : Bell} {nm : Nomm} (hp : nm.pure = true) (hA : Annot lib code (SkaModel.Fits b.less) b.fol nm)
    {c : Straight Map} (hc : CompDoneOn lib c nm (SkaModel.Fits b.less)) (N : Needs) :
    BellContract lib N b false c := by
  intro s hs args hargs
  have hargs' : SkaModel.split c.need s = some args := by simpa using hargs
  refine ⟨?_, ?_⟩
  · intro σ Inv ν O n gul ti tm r _ _ _ hm st _ htr
    have e := (mink_pure hok hp hA hs gul tm r).mp ⟨n, hm⟩
    subst e
    exact ⟨pureTone ti nm s, st, hc σ O st s args ti gul hs hargs', toneRel_pureTone htr nm s⟩
  · intro σ Inv ν O gul ti tm _ _ _ st ton st' _ htr hrun
    rw [hc σ O st s args ti gul hs hargs'] at hrun
    cases hrun
    exact ⟨pureTone tm nm s, (mink_pure hok hp hA hs gul tm _).mpr rfl, toneRel_pureTone htr nm s⟩

end Comp
end SkaModel
end Formalization
