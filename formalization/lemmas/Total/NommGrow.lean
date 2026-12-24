import lemmas.Total.StartCache

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The semantics of a nomm when the code table grows (track TOT, run twenty-one, task 3)

`nommStep` reads the code table at the direct call only.  So where a code table is closed under the callees of
its nomms (`CodeIn`: what `CallsCover` with `CallsIn` give of `code.long-ska`), a table that extends it runs the
nomms of the old one to the same results, at every fuel: **`nommF_grow`**.

Uses: `sureReadAt_scan`, FIN's (SURE-READ) of an entry of `sure.cache` across the scan of a later poke.  (The
premises `hr0` and `hold` of FIN's `naryOK_of_run_start` both need this across the scan; neither is discharged
here.)
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM

variable {M : Type → Type → Type} [Treap M]

/-- The callees of a nomm (its direct calls and its `%mean`s) have code. -/
def CodeIn (code : Bell → Option Nomm) (nm : Nomm) : Prop := ∀ k, k ∈ callB nm → ∃ nk, code k = some nk

/-- **One level of the semantics, under a code table that grows.** -/
theorem nommStep_grow (lib : Lib) (gul : Noun) {code code' : Bell → Option Nomm}
    (hext : ∀ b nb, code b = some nb → code' b = some nb) (hcl : ∀ b nb, code b = some nb → CodeIn code nb)
    {go go' : Trace → Noun → Nomm → Option Tone} (mk : Trace → Noun → Noun → Option Tone)
    (hg : ∀ nm, CodeIn code nm → ∀ t s, go' t s nm = go t s nm) (t : Trace) (s : Noun) (nm : Nomm)
    (hn : CodeIn code nm) :
    nommStep lib gul code' go' mk t s nm = nommStep lib gul code go mk t s nm := by
  cases nm with
  | cons p q =>
    have hp := hg p (fun k hk => hn k (by simp only [callB, List.mem_append]; exact Or.inl hk))
    have hq := hg q (fun k hk => hn k (by simp only [callB, List.mem_append]; exact Or.inr hk))
    simp only [nommStep, hp, hq]
  | n0 a => rfl
  | n1 k => rfl
  | n2 p q info =>
    cases info with
    | none =>
      have hp := hg p (fun k hk => hn k (by simp only [callB, List.mem_append]; exact Or.inl hk))
      have hq := hg q (fun k hk => hn k (by simp only [callB, List.mem_append]; exact Or.inr hk))
      simp only [nommStep, hp, hq]
    | some bk =>
      obtain ⟨b, k0⟩ := bk
      have hp := hg p (fun k hk => hn k (by
        simp only [callB, List.mem_cons, List.mem_append]; exact Or.inr (Or.inl hk)))
      have hq := hg q (fun k hk => hn k (by
        simp only [callB, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr hk)))
      obtain ⟨nb, hnb⟩ := hn b (List.mem_cons_self ..)
      have hb := hg nb (hcl b nb hnb)
      simp only [nommStep, hp, hq, hnb, hext b nb hnb, Option.bind_some, hb]
  | n3 p =>
    have hp := hg p (fun k hk => hn k (by simp only [callB]; exact hk))
    simp only [nommStep, hp]
  | n4 p =>
    have hp := hg p (fun k hk => hn k (by simp only [callB]; exact hk))
    simp only [nommStep, hp]
  | n5 p q =>
    have hp := hg p (fun k hk => hn k (by simp only [callB, List.mem_append]; exact Or.inl hk))
    have hq := hg q (fun k hk => hn k (by simp only [callB, List.mem_append]; exact Or.inr hk))
    simp only [nommStep, hp, hq]
  | n6 p q r =>
    have hp := hg p (fun k hk => hn k (by simp only [callB, List.mem_append]; exact Or.inl hk))
    have hq := hg q (fun k hk => hn k (by simp only [callB, List.mem_append]; exact Or.inr (Or.inl hk)))
    have hr := hg r (fun k hk => hn k (by simp only [callB, List.mem_append]; exact Or.inr (Or.inr hk)))
    simp only [nommStep, hp, hq, hr]
  | n7 p q =>
    have hp := hg p (fun k hk => hn k (by simp only [callB, List.mem_append]; exact Or.inl hk))
    have hq := hg q (fun k hk => hn k (by simp only [callB, List.mem_append]; exact Or.inr hk))
    simp only [nommStep, hp, hq]
  | n10 a v q =>
    have hv := hg v (fun k hk => hn k (by simp only [callB, List.mem_append]; exact Or.inl hk))
    have hq := hg q (fun k hk => hn k (by simp only [callB, List.mem_append]; exact Or.inr hk))
    simp only [nommStep, hv, hq]
  | n11s tag q body =>
    have hq := hg q (fun k hk => hn k (by simp only [callB]; exact hk))
    simp only [nommStep, hq]
  | n11d tag h q body =>
    have hh := hg h (fun k hk => hn k (by simp only [callB, List.mem_append]; exact Or.inl hk))
    have hq := hg q (fun k hk => hn k (by simp only [callB, List.mem_append]; exact Or.inr hk))
    simp only [nommStep, hh, hq]
  | n12 p q =>
    have hp := hg p (fun k hk => hn k (by simp only [callB, List.mem_append]; exact Or.inl hk))
    have hq := hg q (fun k hk => hn k (by simp only [callB, List.mem_append]; exact Or.inr hk))
    simp only [nommStep, hp, hq]
  | mean p b q body k0 =>
    have hp := hg p (fun k hk => hn k (by
      simp only [callB, List.mem_cons, List.mem_append]; exact Or.inr (Or.inl hk)))
    have hq := hg q (fun k hk => hn k (by
      simp only [callB, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr hk)))
    simp only [nommStep, hp, hq]

/-- **The semantics of a nomm whose callees have code is the same under a code table that extends a closed
one**, at every fuel. -/
theorem nommF_grow (lib : Lib) (gul : Noun) {code code' : Bell → Option Nomm}
    (hext : ∀ b nb, code b = some nb → code' b = some nb) (hcl : ∀ b nb, code b = some nb → CodeIn code nb) :
    ∀ (n : Nat) (nm : Nomm), CodeIn code nm → ∀ (t : Trace) (s : Noun),
      nommF lib gul code' n t s nm = nommF lib gul code n t s nm
  | 0, _, _, _, _ => rfl
  | n + 1, nm, hn, t, s => by
    show nommStep lib gul code' (nommF lib gul code' n) (minkF lib gul n) t s nm =
      nommStep lib gul code (nommF lib gul code n) (minkF lib gul n) t s nm
    exact nommStep_grow lib gul hext hcl (minkF lib gul n)
      (fun nm' h' t s => nommF_grow lib gul hext hcl n nm' h' t s) t s nm hn

/-- **The code table of `long-ska` is closed under the callees of its nomms** ((T-COVER) with `CallsIn`). -/
theorem codeIn_real {L : LongB M} (hcov : CallsCover L.code) (hin : CallsIn L.code) :
    ∀ b nb, realOf L.code b = some nb → CodeIn (realOf L.code) nb := by
  intro b nb hb k hk
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨e', he'⟩ := hin b e k he (hcov b e he k hk)
  exact ⟨e'.nomm, by simp [realOf, he']⟩

/-- **FIN's (SURE-READ) of an entry of `sure.cache` across the scan**: the code table keeps its old entries, so
(SURE-READ) at a bell with code holds at the new table. -/
theorem sureReadAt_scan {gul : Noun} {L L' : LongB M}
    (hold : ∀ b e, Treap.get L.code b = some e → Treap.get L'.code b = some e) (hcov : CallsCover L.code)
    (hin : CallsIn L.code) {b : Bell} {sur : NeedOrd} (hb : ∃ e, Treap.get L.code b = some e)
    (h : Drv.SureReadAt (gul := gul) (realOf L.code) b sur) : Drv.SureReadAt (gul := gul) (realOf L'.code) b sur := by
  have hext : ∀ b nb, realOf L.code b = some nb → realOf L'.code b = some nb := by
    intro b nb hb
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb
    simp [realOf, hold b e he]
  intro nb hnb x hx z a hz hs m t r hr
  obtain ⟨e0, he0⟩ := hb
  have hnb0 : realOf L.code b = some e0.nomm := by simp [realOf, he0]
  rw [hext b _ hnb0] at hnb
  cases hnb
  rw [nommF_grow libT gul hext (codeIn_real hcov hin) m e0.nomm (codeIn_real hcov hin b _ hnb0) t x] at hr
  exact h e0.nomm hnb0 x hx z a hz hs m t r hr

end Formalization.SkaModel.Total
