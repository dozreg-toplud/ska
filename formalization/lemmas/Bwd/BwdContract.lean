import lemmas.Bwd.BwdFolS
import lemmas.Fin.FinContract

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part twenty: the converse of (PROG) at the code of a `%full` poke (track BWD, run two, 2026-12-22)

Track FIN's induction of the assembly at the indirect call (`lemmas/Fin/FinContract.lean`) takes, for its
backward half `NokBwd`, the hypothesis `ProgB`: what the hybrid of the table behind a `%full` poke, with the
reference at the indirect calls (`nkRef`), returns on the code of the poke, the reference returns on `[u f]`.

`progB_of_mono`: `ProgB` from the recursion of (BWD) (`prog_bwd_subj_mink`, `BwdProg.lean`), where the code of
the poke is an entry by subject of the table (`FullMono`, track FIN's, with the formula of the bell).  Its
hypotheses on the table are track FIN's `htab` of `progF_of_mono` AS IT IS, and the three that the converse adds:
(BWD) of every entry by arguments (`FinBwd`), of every entry by subject (`FinMonoBwd`), and `NeedDetT`.  The two
clauses of the indirect-call answer are theorems at `nkRef` (`nkRef_fwd`, `nkRef_bwd`).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {gul : Noun}

variable {σ : Type} {poke : σ → Ovum → Option (SkaModel.Prod TM × σ)} {Inv : σ → Prop} {PG : σ → Prog}

/-- **`ProgB` from (BWD) of every entry of the table of every state behind a `%full` poke.** -/
theorem progB_of_mono {CD : σ → Bell → Option Nomm} (hmono : FullMono (poke := poke) (Inv := Inv) (PG := PG) CD)
    (htab : ∀ (st : σ) (u f : Noun) (b : Bell) (c : Straight TM) (new : Noun) (st1 : σ), Inv st →
      poke st (Ovum.full u f) = some (SkaModel.Prod.ir b c new, st1) →
      CodeOK libT (CD st1) ∧ FolOK (gul := gul) (CD st1) ∧ NeedDet (gul := gul) (CD st1) (PG st1).need ∧ (PG st1).Closed ∧
        (∀ b nm str, CD st1 b = some nm → (PG st1).nary b = some str → NaryOK (gul := gul) (PG st1).need (CD st1) b nm str) ∧
        (∀ b nm str, CD st1 b = some nm → (PG st1).mono b = some str → MonoOK (gul := gul) (PG st1).need (CD st1) nm str))
    (hbwd : ∀ (st : σ) (u f : Noun) (b : Bell) (c : Straight TM) (new : Noun) (st1 : σ), Inv st →
      poke st (Ovum.full u f) = some (SkaModel.Prod.ir b c new, st1) →
      (∀ b nm str, CD st1 b = some nm → (PG st1).nary b = some str → FinBwd (gul := gul) (PG st1).need (CD st1) b nm str) ∧
      (∀ b nm str, CD st1 b = some nm → (PG st1).mono b = some str → FinMonoBwd (gul := gul) (PG st1).need (CD st1) nm str) ∧
      NeedDetT (gul := gul) (CD st1) (PG st1).need) :
    ProgB (gul := gul) poke Inv PG := by
  intro st u f b c new st1 d r0 hI hp he
  obtain ⟨b', nm, hcd, hmo, hfit, hfol⟩ := hmono st u f b c new st1 hI hp
  obtain ⟨hc, hfolOK, hdet, hcl, hNa, hMo⟩ := htab st u f b c new st1 hI hp
  obtain ⟨hAB, hMB, hdetT⟩ := hbwd st u f b c new st1 hI hp
  subst hfol
  obtain ⟨r, ⟨m, hm⟩, hbl⟩ := prog_bwd_subj_mink (gul := gul) (nk := nkRef) hc hfolOK hdet hcl (finAt_table hc hNa)
    (finMonoAt_table hc hMo) (fun u f r m hr => nkRef_fwd hr) hAB hMB hdetT (fun u f r hr => nkRef_bwd hr)
    hcd hmo hfit he
  exact ⟨r, m, hm, hbl⟩

#print axioms progB_of_mono

end Formalization.SkaModel.RunSpec
