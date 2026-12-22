import lemmas.Total.ExecCong

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The contract of an entry by arguments across the cut: `NaryOKc` (track TOT, run twenty-two, task 2 (a), (b))

`NaryOK` (`lemmas/Fin/FinProgTop.lean` 101) has the clause "the needs of the witness environment are needs of the
table".  The cut makes the table smaller, so the clause does not survive it.

* `NaryOKc`: `NaryOK` with that clause said only of the bells that the straight CALLS (by arguments, and by
  subject: the clause `soft` of `OracleAt` reads the need of a bell called by subject, as the fall of a
  pessimized shape calls the bell itself).  `NaryOK.toC : NaryOK → NaryOKc`.
* **FINDING**: `NaryOKc` does NOT give `FinAt` at the table by a congruence of the execution alone.  `FinAt needE`
  (what RN1's `fin_of_cls` concludes, at the needs `needE` of the witness environment) is said of every oracle
  that satisfies `OracleAt` at ALL of `needE`; the execution reads the oracle only at the calls of the straight
  (`execEntry_agree`), but to use `FinAt needE` an oracle that is right at the cut table has to be completed to
  one that is right at the uncalled bells of `needE` as well, and nothing says that such an oracle exists (the
  clause `args` of `OracleAt` at a need that is not the need of any straight).  `finAt_of_fill` is what goes
  through: with a FILLER (an oracle that satisfies `OracleAt` at `needE`) the two are mixed (`mixO`, `mixO_at`)
  and `FinAt` at the table follows.  `finAt_of_naryc`: the consumer `finAt_of_nary` from `NaryOKc` and a filler.
* The way that needs no filler and no change of `NaryOK` is in `ExecCong.lean`: keep the contract at the table
  that was not cut and cross the cut with the execution (`prog_cut_args`, `prog_cut_subj`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-- **The calls of a straight**: the bell and the mode of every op and end of its blocks that calls the oracle. -/
def CallsOf (s : Straight TM) : Bell → Bool → Prop := fun a m =>
  ∃ k b, HoonMap.get s.blocks k = some b ∧ ((∃ p ∈ b.body, poleCall p = some (a, m)) ∨ finCall b.fin = some (a, m))

theorem strCalls_callsOf (s : Straight TM) : StrCalls (CallsOf s) s := by
  intro k b hb
  exact ⟨fun p hp c hc => ⟨k, b, hb, Or.inl ⟨p, hp, hc⟩⟩, fun c hc => ⟨k, b, hb, Or.inr hc⟩⟩

/-- **`NaryOK` with its first clause at the bells the straight calls.** -/
def NaryOKc (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM) :
    Prop :=
  ∃ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sf : Bool) (keep : Bool) (was prev : Option NeedOrd)
    (topB : NeedOrd) (out : MemOut TM),
    (∀ a m nd, CallsOf str a m → env.need a = some nd → need a = some nd) ∧ EnvOK env snd code ∧
    SureRead env code ∧ Cls env snd code false sf none nm ∧
    memberDone env snd b nm keep was prev topB = some out ∧ out.str = str ∧
    ∀ (pes : Option NeedOrd) (S : MemberSteps env snd b nm pes str),
      capeNorm S.cape = true ∧
      (pes.isSome = true → env.need b = some str.need)

/-- **`MonoOK` with its first clause at the bells the straight calls.** -/
def MonoOKc (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (nm : Nomm) (str : Straight TM) : Prop :=
  ∃ (env : CallEnv) (snd : Nomm → NeedOrd → Bool),
    (∀ a m nd, CallsOf str a m → env.need a = some nd → need a = some nd) ∧ EnvOK env snd code ∧
    unaryDone env snd nm = some str

theorem NaryOK.toC {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : NaryOK need code b nm str) : NaryOKc need code b nm str := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, out, hle, rest⟩ := h
  exact ⟨env, snd, sf, keep, was, prev, topB, out, fun a _ nd _ ha => hle a nd ha, rest⟩

theorem MonoOK.toC {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm} {str : Straight TM}
    (h : MonoOK need code nm str) : MonoOKc need code nm str := by
  obtain ⟨env, snd, hle, rest⟩ := h
  exact ⟨env, snd, fun a _ nd _ ha => hle a nd ha, rest⟩

/-- **`NaryOKc` survives a change of the table that keeps the needs of the bells the straight calls** (the cut
under F2, a table that grows). -/
theorem NaryOKc.of_agree {need need' : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : NaryOKc need code b nm str)
    (hk : ∀ a m nd, CallsOf str a m → need a = some nd → need' a = some nd) : NaryOKc need' code b nm str := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, out, hle, rest⟩ := h
  exact ⟨env, snd, sf, keep, was, prev, topB, out, fun a m nd hc ha => hk a m nd hc (hle a m nd hc ha), rest⟩

/-! ## The mix of two oracles -/

open Classical in
/-- The oracle `O` on the calls of `C`, the oracle `O₀` on the others. -/
noncomputable def mixO (C : Bell → Bool → Prop) (O O₀ : Oracle σ) : Oracle σ :=
  ⟨fun st a m vals t gul => if C a m then O.call st a m vals t gul else O₀.call st a m vals t gul, O.nok⟩

open Classical in
theorem mixO_in {C : Bell → Bool → Prop} {O O₀ : Oracle σ} {a : Bell} {m : Bool} (h : C a m) (st : σ)
    (vals : List Noun) (t : Trace) (gul : Noun) :
    (mixO C O O₀).call st a m vals t gul = O.call st a m vals t gul := by
  show (if C a m then _ else _) = _
  rw [if_pos h]

open Classical in
theorem mixO_out {C : Bell → Bool → Prop} {O O₀ : Oracle σ} {a : Bell} {m : Bool} (h : ¬ C a m) (st : σ)
    (vals : List Noun) (t : Trace) (gul : Noun) :
    (mixO C O O₀).call st a m vals t gul = O₀.call st a m vals t gul := by
  show (if C a m then _ else _) = _
  rw [if_neg h]

theorem mixO_agree (C : Bell → Bool → Prop) (O O₀ : Oracle σ) : OAgree C (mixO C O O₀) O :=
  ⟨fun _ _ _ _ => rfl, fun st a m vals t gul hc => mixO_in hc st vals t gul⟩

/-- **The mix satisfies `OracleAt` at the needs `needE`**, when `O` satisfies it at a table that has the needs
of `needE` at the bells of `C`, and `O₀` satisfies it at `needE`. -/
theorem mixO_at {C : Bell → Bool → Prop} {O O₀ : Oracle σ} {code : Bell → Option Nomm}
    {need needE : Bell → Option NeedOrd} {n k : Nat} (h : OracleAt O code need n k)
    (h0 : OracleAt O₀ code needE n k)
    (hag : ∀ a m nd, C a m → needE a = some nd → need a = some nd) : OracleAt (mixO C O O₀) code needE n k where
  args := fun st b nm x vals t r m hm hb hx hv hr => by
    by_cases c : C b false
    · rw [mixO_in c]
      refine h.args st b nm x vals t r m hm hb hx ?_ hr
      cases hn : needE b with
      | none => rw [hn] at hv; cases hv
      | some nd => rw [hn] at hv; rw [hag b false nd c hn]; exact hv
    · rw [mixO_out c]
      exact h0.args st b nm x vals t r m hm hb hx hv hr
  subj := fun st b nm x t r m hm hb hx hr => by
    by_cases c : C b true
    · rw [mixO_in c]; exact h.subj st b nm x t r m hm hb hx hr
    · rw [mixO_out c]; exact h0.subj st b nm x t r m hm hb hx hr
  soft := fun st b nm nd x y t r m hm hb hn hx hxy hr => by
    by_cases c : C b true
    · rw [mixO_in c]; exact h.soft st b nm nd x y t r m hm hb (hag b true nd c hn) hx hxy hr
    · rw [mixO_out c]; exact h0.soft st b nm nd x y t r m hm hb hn hx hxy hr
  nok := h.nok
  trace := fun st b m vals t t' gul ht => by
    by_cases c : C b m
    · rw [mixO_in c, mixO_in c]; exact h.trace st b m vals t t' gul ht
    · rw [mixO_out c, mixO_out c]; exact h0.trace st b m vals t t' gul ht

/-! ## The consumer -/

/-- **A FILLER for the needs `needE`**: beside every oracle that is right at the table there is one that is right
at `needE`.  NOT a theorem of anything here: it is what the weakened clause leaves open. -/
def Filler (code : Bell → Option Nomm) (need needE : Bell → Option NeedOrd) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (fuel : Nat), OracleAt O code need fuel 1 → ∃ O₀ : Oracle σ, OracleAt O₀ code needE fuel 1

/-- A table that has the needs `needE` has a filler for them: the oracle itself. -/
theorem filler_of_le {code : Bell → Option Nomm} {need needE : Bell → Option NeedOrd}
    (hle : ∀ a nd, needE a = some nd → need a = some nd) : Filler code need needE :=
  fun O _ hO => ⟨O, hO.need_le hle⟩

/-- **(FIN) at the table from (FIN) at the needs of the witness environment, the agreement at the calls of the
straight, and a filler.** -/
theorem finAt_of_fill {need needE : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : FinAt needE code b nm str)
    (hag : ∀ a m nd, CallsOf str a m → needE a = some nd → need a = some nd) (hf : Filler code need needE) :
    FinAt need code b nm str := by
  intro σ O st trace subj vals fuel hO hfit hfit2 hret hsplit
  obtain ⟨O₀, h0⟩ := hf O fuel hO
  have e := h (mixO (CallsOf str) O O₀) st trace subj vals fuel (mixO_at hO h0 hag) hfit hfit2 hret hsplit
  rw [execEntry_agree (mixO_agree (CallsOf str) O O₀) (strCalls_callsOf str)] at e
  exact e

/-- **The consumer `finAt_of_nary` from `NaryOKc`**: it goes through with a filler for the needs of the witness
environment (`FillerOK`), and not without one. -/
theorem finAt_of_naryc {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (hc : CodeOK libT code) (hcb : code b = some nm) (h : NaryOKc need code b nm str)
    (hf : ∀ env : CallEnv, (∀ a m nd, CallsOf str a m → env.need a = some nd → need a = some nd) →
      Filler code need env.need) : FinAt need code b nm str := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, out, hle, hen, hsr, hcl, hm, hstr, hOw⟩ := h
  subst hstr
  obtain ⟨pes, ⟨S⟩⟩ := memberDone_steps hm
  obtain ⟨hcn, hnb⟩ := hOw pes S
  cases pes with
  | none => exact finAt_of_fill (fin_of_cls env snd code b nm hc hen hsr hcl S hcn) hle (hf env hle)
  | some np =>
    exact finAt_of_fill (fin_of_cls_pes env snd code b nm hc hen hsr hcl S hcn hcb (hnb rfl)) hle (hf env hle)

end Formalization.SkaModel.Total
