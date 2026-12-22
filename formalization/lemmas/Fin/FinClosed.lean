import lemmas.Fin.FinProg
import lemmas.Total.CodeClosed

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `P.Closed` at the program of a state of the pokes, from the totality track's `StrClosed` (track FIN, run
seventeen, 2026-12-22)

(PROG) (`FinProgTop.lean`) takes `P.Closed` (`FinProg.lean`): every op that calls BY SUBJECT, in every code of the
program, calls a bell that has a code by subject in the program.  The Hoon compiles callees on demand, so the
caches of a state are not closed; what is closed is what the pokes ANSWER.

**The program of a state** (`progD`): the code of a bell in a mode is the straight that a `%dire` poke of that
bell and mode returns from the state.

**`progD_closed`**: `progD` of a state with the totality track's invariant `InvXN` is closed.  It is derived from
the totality track's facts, and NO second closure premise is stated:

* `StrClosed` (`lemmas/Total/CodeClosed.lean`, a named premise there, not proved): every bell of a call op of a
  straight that a `%dire` poke returns is reached, in the call graph of the code table, from the bell of the poke;
* `direAnswersGE` (a theorem there, under the totality premises `SoftRetX`, `WalkPre`, `WalkPreN`, `FinishOpt`):
  a `%dire` poke returns, in either mode, at every bell that the call graph reaches from a bell with code;
* `dire_code` (a theorem there): a `%dire` poke that returns leaves the code table as it is, returns an `%ir`, and
  its bell has code.

`StrClosed` says more than `P.Closed` asks: it speaks of the call ops by arguments, of the call ends and of the
`%hmp` ops too (`StrBells`), `P.Closed` of the ops by subject only (`subjIn_of_strBells`).  The general form is
`closed_of_strBells`: a program whose straights have `StrBells` of a relation whose targets have a code by subject
is closed.

What `progD` leaves to the simulation (the totality track's `SimF` / `SimB`): that a `%dire` poke at a LATER state
answers with the same straight (report, section 76.4 (ii)). -/

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-! ## 1. The bridge between the two readings of the ops -/

theorem poleCall_of_subj {p : Pole} {a : Bell} (h : poleSubj p = some a) : poleCall p = some (a, true) := by
  cases p <;> simp_all [poleSubj, poleCall]

theorem finCall_of_subj {f : Termin} {a : Bell} (h : finSubj f = some a) : finCall f = some (a, true) := by
  cases f <;> simp_all [finSubj, finCall]

/-- The totality track's reading of the ops of a straight gives this track's reading of its ops by subject. -/
theorem subjIn_of_strBells {C : Bell → Prop} {s : Straight TM} (h : StrBells C s) : SubjIn C s := by
  intro o b hb
  obtain ⟨hbody, hfin⟩ := h o b hb
  exact ⟨fun p hp a ha => (hbody p hp).1 (a, true) (poleCall_of_subj ha),
    fun a ha => hfin (a, true) (finCall_of_subj ha)⟩

/-- **A program is closed** when the bells of the ops of each of its codes are in a relation from the bell of the
code (`StrBells`), and every bell in that relation from a bell of the program has a code by subject. -/
theorem closed_of_strBells {P : Prog} {C : Bell → Bell → Prop}
    (hs : ∀ b m c, P.pick b m = some c → StrBells (C b) c)
    (hm : ∀ b m c a, P.pick b m = some c → C b a → (P.mono a).isSome = true) : P.Closed :=
  fun b m c hp o bl hbl =>
    let ⟨h1, h2⟩ := subjIn_of_strBells (hs b m c hp) o bl hbl
    ⟨fun p hpm a ha => hm b m c a hp (h1 p hpm a ha), fun a ha => hm b m c a hp (h2 a ha)⟩

/-! ## 2. The program of a state of the pokes -/

/-- The straight of a product of a poke. -/
def prodStr : Prod TM → Option (Straight TM)
  | Prod.ir _ c _ => some c
  | _ => Option.none

/-- **The straight that a `%dire` poke of the bell `b` in the mode `m` returns from the state** (`m = true`: by
subject, `+compiled-mono`; `m = false`: by arguments, `+compiled-nary`). -/
noncomputable def direStr (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (env : Env Total.Regs) (fold frozen : Bool)
    (st : CSt M TM (JX M Total.Regs) H (CRX M)) (b : Bell) (m : Bool) : Option (Straight TM) :=
  (pokeSF (armsI A0 env fold frozen) (optArm passesH) st (Ovum.dire b m)).bind fun r => prodStr r.1

/-- **The program of a state of the pokes**: what the `%dire` pokes answer from it. -/
noncomputable def progD (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (env : Env Total.Regs) (fold frozen : Bool)
    (st : CSt M TM (JX M Total.Regs) H (CRX M)) : Prog :=
  ⟨fun b => direStr A0 env fold frozen st b false, fun b => direStr A0 env fold frozen st b true⟩

theorem progD_pick (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (env : Env Total.Regs) (fold frozen : Bool)
    (st : CSt M TM (JX M Total.Regs) H (CRX M)) (b : Bell) (m : Bool) :
    (progD A0 env fold frozen st).pick b m = direStr A0 env fold frozen st b m := by
  cases m <;> rfl

/-- A code of the program of a state is the straight of the `%ir` of its bell that the poke returns. -/
theorem direStr_some {A0 : Arms M TM (JX M Total.Regs) H (CRX M)} {lib : Lib} {env : Env Total.Regs} {fold frozen : Bool}
    {st : CSt M TM (JX M Total.Regs) H (CRX M)} (hI : InvXN (M := M) (H := H) lib RGN st) {b : Bell} {m : Bool}
    {c : Straight TM} (h : direStr A0 env fold frozen st b m = some c) :
    ∃ st', pokeSF (armsI A0 env fold frozen) (optArm passesH) st (Ovum.dire b m) =
        some (Prod.ir b c (Noun.atom 0), st') ∧ st'.long = st.long ∧
      ∃ e, Treap.get st.long.code b = some e := by
  unfold direStr at h
  obtain ⟨⟨out, st'⟩, hp, hs⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hl, ⟨c', rfl⟩, hb⟩ := dire_code (stepArms_I A0 env fold frozen) hI hp
  cases hs
  exact ⟨st', hp, hl, hb⟩

/-- **The program of a state of the pokes is closed**, from the totality track's `StrClosed` and its theorem
`direAnswersGE`.  No closure premise of this track. -/
theorem progD_closed (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {lib : Lib} {env : Env Total.Regs} {fold frozen : Bool}
    (hsoft : SoftRetX M Total.Regs lib sccFuelX) (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    (hcl : StrClosed (M := M) (H := H) A0 lib env fold frozen)
    {st : CSt M TM (JX M Total.Regs) H (CRX M)} (hI : InvXN (M := M) (H := H) lib RGN st) :
    (progD A0 env fold frozen st).Closed := by
  refine closed_of_strBells (C := fun b a => CReach st.long.code b a) ?_ ?_
  · intro b m c hp
    rw [progD_pick] at hp
    obtain ⟨st', hpk, hl, -⟩ := direStr_some hI hp
    have h := hcl st (Ovum.dire b m) b c (Noun.atom 0) st' hI (Or.inl ⟨b, m, rfl⟩) hpk
    rw [hl] at h
    exact h
  · intro b m c a hp hr
    rw [progD_pick] at hp
    obtain ⟨st', hpk, hl, hb⟩ := direStr_some hI hp
    obtain ⟨⟨out, st2⟩, hp2⟩ := direAnswersGE A0 (env := env) (fold := fold) (frozen := frozen) hsoft hW hWN hF
      hI.inv.inv.inv.callsIn (⟨hI, CodeLe.refl _⟩ : InvGE lib st.long.code st) hb hr true
    obtain ⟨-, ⟨c2, rfl⟩, -⟩ := dire_code (stepArms_I A0 env fold frozen) hI hp2
    show (direStr A0 env fold frozen st a true).isSome = true
    unfold direStr
    rw [hp2]
    rfl

end QRet
end SkaModel
end Formalization

section Axioms
open Formalization.SkaModel.QRet
#print axioms closed_of_strBells
#print axioms progD_closed
end Axioms
