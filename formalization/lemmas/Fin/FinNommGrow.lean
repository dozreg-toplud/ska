import lemmas.Total.ScanArmRet

/-!
# The semantics of a nomm when the code table grows: a COPY (track FIN, run fifteen)

A COPY, under other names, of three proofs of the totality track's `lemmas/Total/NommGrow.lean` (`CodeIn`,
`nommStep_grow`, `nommF_grow`, `codeIn_real`; here `CodeInQ`, `nommStep_growQ`, `nommF_growQ`, `codeInQ_real`).

WHY A COPY: `NommGrow.lean` imports `lemmas/Total/StartCache.lean`, which declares `Total.reachI_invS`, and so
does `lemmas/Total/DireSteps.lean`, which `lemmas/Total/CodeClosed.lean` (read by `FinQRetTab.lean`) imports: no
module can import both (2026-12-22, reported to the coordinator).  DELETE THIS FILE and import `NommGrow.lean`
in `FinQRetPure.lean` once the clash is gone.
-/

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total

variable {M : Type → Type → Type} [Treap M]

/-- The callees of a nomm (its direct calls and its `%mean`s) have code. -/
def CodeInQ (code : Bell → Option Nomm) (nm : Nomm) : Prop := ∀ k, k ∈ callB nm → ∃ nk, code k = some nk

/-- **One level of the semantics, under a code table that grows.** -/
theorem nommStep_growQ (lib : Lib) (gul : Noun) {code code' : Bell → Option Nomm}
    (hext : ∀ b nb, code b = some nb → code' b = some nb) (hcl : ∀ b nb, code b = some nb → CodeInQ code nb)
    {go go' : Trace → Noun → Nomm → Option Tone} (mk : Trace → Noun → Noun → Option Tone)
    (hg : ∀ nm, CodeInQ code nm → ∀ t s, go' t s nm = go t s nm) (t : Trace) (s : Noun) (nm : Nomm)
    (hn : CodeInQ code nm) :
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
theorem nommF_growQ (lib : Lib) (gul : Noun) {code code' : Bell → Option Nomm}
    (hext : ∀ b nb, code b = some nb → code' b = some nb) (hcl : ∀ b nb, code b = some nb → CodeInQ code nb) :
    ∀ (n : Nat) (nm : Nomm), CodeInQ code nm → ∀ (t : Trace) (s : Noun),
      nommF lib gul code' n t s nm = nommF lib gul code n t s nm
  | 0, _, _, _, _ => rfl
  | n + 1, nm, hn, t, s => by
    show nommStep lib gul code' (nommF lib gul code' n) (minkF lib gul n) t s nm =
      nommStep lib gul code (nommF lib gul code n) (minkF lib gul n) t s nm
    exact nommStep_growQ lib gul hext hcl (minkF lib gul n)
      (fun nm' h' t s => nommF_growQ lib gul hext hcl n nm' h' t s) t s nm hn

/-- **The code table of `long-ska` is closed under the callees of its nomms** ((T-COVER) with `CallsIn`). -/
theorem codeInQ_real {L : LongB M} (hcov : CallsCover L.code) (hin : CallsIn L.code) :
    ∀ b nb, realOf L.code b = some nb → CodeInQ (realOf L.code) nb := by
  intro b nb hb k hk
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨e', he'⟩ := hin b e k he (hcov b e he k hk)
  exact ⟨e'.nomm, by simp [realOf, he']⟩

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.QRet.nommF_growQ
#print axioms Formalization.SkaModel.QRet.codeInQ_real
