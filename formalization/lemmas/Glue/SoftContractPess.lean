import lemmas.Ska.Contract

/-!
# PESSCOMP is false in its forward half: the fall of `+coerce-soft` calls the bell at the same fuel (track S4)

`softPess` (`Glue/Linked17Fin.lean`) asks `BellContract` of the n-ary straight of a pessimized
finish (`finPes` at `some (b, np)`, `+coerce-soft`).  When `+coerce-soft` makes tries (`req ≠ []`),
the straight's entry block runs one `+mono-try-call` per try and falls, on a subject whose part
does not fit the try's need, to a block that conses the subject back (`+soft-cons`) and TAIL-CALLS
THE BELL ITSELF BY SUBJECT (`jumpOpR b rin (some rub) []`: `%jsp b rub`, or `%jsf` with its ring).
No Nock step lies between the entry and that call: the code's answer on such a subject is the
oracle's answer to `b` by subject on the same subject, at the same fuel.

`ContractFwd` at the fuel `n` asks the code to answer whenever `+mink` answers with `n` fuel, under
an oracle that answers only the calls `+mink` answers with LESS than `n` fuel (`OracleFwd`, `j < n`).
At the least fuel `n` of `[s b.fol]` the oracle may refuse `b`'s call on `s`, and the code then
returns nothing.  So:

* **`not_contractFwd_of_selfCall`**: a straight whose run on `args` is the oracle's answer to `b` by
  subject on `[s]` does NOT meet `ContractFwd .. s b.fol args` once one oracle meets the premises at
  the least fuel of `[s b.fol]` (`dropCall`: that oracle with the one call refused is another);
* **`not_contractFwd_of_selfCall_one`**: with no premise on oracles where `+mink` answers with fuel
  `1` (`OracleFwd` at `1` asks nothing).

`Glue/SoftContractPessCheck.lean` has the witnesses: the model's pessimized finish of `[0 6]` fails
`BellContract` (`pesS_not_contract`) where the plain one meets it (`plainS_contract`), and the real
pessimized straight of `r4-9` (`Ska/SccLoopPessData.lean`) on a subject of its bell's sock that fits
the pessimized need and fails the first try runs as exactly the oracle's answer to the bell by
subject on that subject (`fallR`).  The backward half (`ContractBwd`) is not touched by this:
`OracleBwd` has no fuel.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock

section
variable {σ : Type}

open Classical in
/-- **The oracle `O` with one call refused**: `b` by subject on `[s]`, from the trace `[]`, at the
scry gate `gul`. -/
noncomputable def dropCall (O : Oracle σ) (b : Bell) (s gul : Noun) : Oracle σ where
  call st b' m vals t g := if b' = b ∧ m = true ∧ vals = [s] ∧ t = [] ∧ g = gul then none
    else O.call st b' m vals t g
  nok := O.nok

theorem dropCall_self (O : Oracle σ) (b : Bell) (s gul : Noun) (st : σ) :
    (dropCall O b s gul).call st b true [s] [] gul = none := by
  simp [dropCall]

/-- Refusing a call keeps `OracleSteps`. -/
theorem oracleSteps_dropCall {Inv : σ → Prop} {ν : σ → Needs} {O : Oracle σ} (h : OracleSteps Inv ν O)
    (b : Bell) (s gul : Noun) : OracleSteps Inv ν (dropCall O b s gul) where
  call := fun st b' m vals t g ton st' hI he => by
    unfold dropCall at he
    simp only at he
    split at he
    · cases he
    · exact h.call st b' m vals t g ton st' hI he
  nok := h.nok

/-- **Refusing the call of `b` on `s` keeps `OracleFwd` at `n`** when `+mink` does not answer
`[s b.fol]` from `[]` with less than `n` fuel. -/
theorem oracleFwd_dropCall {lib : Lib} {Inv : σ → Prop} {ν : σ → Needs} {O : Oracle σ} {n : Nat}
    (h : OracleFwd lib Inv ν O n) {b : Bell} {s gul : Noun}
    (hmin : ∀ j, j < n → minkF lib gul j [] s b.fol = none) : OracleFwd lib Inv ν (dropCall O b s gul) n where
  call := fun st b' m vals ti tm g s' j r hI hj hfit hargs hfr hmk => by
    unfold dropCall
    simp only
    split
    · rename_i hk
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hk
      unfold argsFor at hargs
      cases hb : ν st b' true with
      | none => rw [hb] at hargs; cases hargs
      | some nd =>
        rw [hb] at hargs
        simp only [Option.bind_some, if_true, Option.some.injEq, List.cons.injEq, and_true] at hargs
        subst hargs
        cases hfr
        rw [hmin j hj] at hmk
        cases hmk
    · exact h.call st b' m vals ti tm g s' j r hI hj hfit hargs hfr hmk
  nok := h.nok

end

section
variable {Map : Type → Type} [HoonMap Map]

/-- **A straight whose run is a call of its own bell by subject, at the same fuel, does not meet
the forward contract**: if the run of `c` on `args` (from `[]`, at `gul`) is, under every oracle,
that oracle's answer to `b` by subject on `[s]`, and `+mink` answers `[s b.fol]` with `n` fuel and
not with less, then one oracle that meets `ContractFwd`'s premises at `n` (from a state of its
invariant) gives another (`dropCall`) under which the run returns nothing. -/
theorem not_contractFwd_of_selfCall {lib : Lib} {N : Needs} {c : Straight Map} {s gul : Noun}
    {args : List Noun} {b : Bell}
    (hrun : ∀ (σ : Type) (O : Oracle σ) (st : σ), execEntry lib O st c args [] gul = O.call st b true [s] [] gul)
    {n : Nat} {r : Tone} (hm : minkF lib gul n [] s b.fol = some r)
    (hmin : ∀ j, j < n → minkF lib gul j [] s b.fol = none)
    {σ : Type} {Inv : σ → Prop} {ν : σ → Needs} {O : Oracle σ} (hN : ∀ st, Inv st → N ≤ ν st)
    (hS : OracleSteps Inv ν O) (hF : OracleFwd lib Inv ν O n) {st : σ} (hI : Inv st) :
    ¬ ContractFwd lib N s b.fol args c := by
  intro hC
  obtain ⟨ton, st', he, -⟩ := hC σ Inv ν (dropCall O b s gul) n gul [] [] r hN (oracleSteps_dropCall hS b s gul)
    (oracleFwd_dropCall hF hmin) hm st hI Forall2.nil
  rw [hrun, dropCall_self] at he
  cases he

/-- **The same with no premise on oracles, where `+mink` answers with fuel `1`** (`OracleFwd` at `1`
asks nothing: `+mink` answers nothing with `0` fuel). -/
theorem not_contractFwd_of_selfCall_one {lib : Lib} {N : Needs} {c : Straight Map} {s gul : Noun}
    {args : List Noun} {b : Bell}
    (hrun : ∀ (σ : Type) (O : Oracle σ) (st : σ), execEntry lib O st c args [] gul = O.call st b true [s] [] gul)
    {r : Tone} (hm : minkF lib gul 1 [] s b.fol = some r) : ¬ ContractFwd lib N s b.fol args c := by
  let O0 : Oracle Unit := ⟨fun _ _ _ _ _ _ => none, fun _ _ _ _ => none⟩
  have hS : OracleSteps (fun _ : Unit => True) (fun _ => N) O0 :=
    { call := fun _ _ _ _ _ _ _ _ _ h => (by cases h)
      nok := fun _ _ _ _ _ _ _ h => (by cases h) }
  have hF : OracleFwd lib (fun _ : Unit => True) (fun _ => N) O0 1 :=
    { call := fun _ _ _ _ _ _ _ _ j _ _ hj _ _ _ hmk => by
        obtain rfl : j = 0 := by omega
        cases hmk
      nok := fun _ _ _ _ j _ _ hj hmk => by
        obtain rfl : j = 0 := by omega
        cases hmk }
  refine not_contractFwd_of_selfCall (σ := Unit) (Inv := fun _ => True) (ν := fun _ => N) (O := O0) (st := ())
    hrun hm (fun j hj => ?_) (fun _ _ => fun _ _ _ h => h) hS hF trivial
  obtain rfl : j = 0 := by omega
  rfl

/-- **The run of the fall of `+coerce-soft` on an atom** (the shape the model's pessimized finish of
`[0 6]` has, `SoftContractPessCheck.lean`): block `0` tests register `0` for a cell and goes to `2`
on an atom; block `2` puts the constant head `0` and conses the subject back, then calls `b` by
subject.  Entered with `[a]`, the code is the oracle's answer to `b` on `[0 a]`. -/
theorem execEntry_fall {lib : Lib} {σ : Type} (O : Oracle σ) (st : σ) {c : Straight Map} {b : Bell}
    (h0 : HoonMap.get c.blocks 0 = some ⟨[], [], Termin.clq 0 ⟨[], 4⟩ ⟨[], 2⟩⟩)
    (h2 : HoonMap.get c.blocks 2 = some ⟨[], [Pole.imm (A 0) 3, Pole.con 3 0 4], Termin.jsp b 4⟩)
    (a : Nat) (t : Trace) (gul : Noun) :
    execEntry lib O st c [A a] t gul = O.call st b true [C (A 0) (A a)] t gul := by
  simp only [execEntry, h0, Option.bind_some]
  rw [execBlob]
  simp only [ne_eq, not_true_eq_false, or_self, if_false, read, regsOf, regsFrom, HoonMap.get_put,
    if_pos, Option.bind_eq_bind, Option.bind_some, h2]
  rw [execBlob]
  simp only [ne_eq, not_true_eq_false, or_self, if_false, execPole, localPole, store, Option.map_some,
    Option.bind_eq_bind, Option.bind_some]
  rw [execBlob]
  simp only [ne_eq, not_true_eq_false, or_self, if_false, execPole, localPole, store, read, HoonMap.get_put,
    Option.bind_eq_bind]
  simp only [if_true, show (3 : Nat) ≠ 0 from by decide, show (0 : Nat) ≠ 3 from by decide, if_false,
    Option.bind_some, Option.map_some]
  rw [execBlob]
  simp [read, HoonMap.get_put]

/-- **A straight with that fall does not meet the n-ary bell contract** of a bell that knows nothing
of its subject and whose formula is `[0 6]`, at a need `[~ this]`: on the subject `[0 5]` (it fits
the need, its tail is an atom) `+mink` crashes with fuel `1`, and the code is the call of the bell
by subject on the same subject (`execEntry_fall`, `not_contractFwd_of_selfCall_one`). -/
theorem not_bellContract_fall {lib : Lib} {N : Needs} {c : Straight Map} {b : Bell} {d : Noun}
    (hl : b.less = Sock.mk Cape.no d) (hf : b.fol = C (A 0) (A 6))
    (hn : c.need = NeedOrd.pair NeedOrd.none NeedOrd.this)
    (h0 : HoonMap.get c.blocks 0 = some ⟨[], [], Termin.clq 0 ⟨[], 4⟩ ⟨[], 2⟩⟩)
    (h2 : HoonMap.get c.blocks 2 = some ⟨[], [Pole.imm (A 0) 3, Pole.con 3 0 4], Termin.jsp b 4⟩) :
    ¬ BellContract lib N b false c := by
  intro hC
  have hfit : SkaModel.Fits b.less (C (A 0) (A 5)) := by rw [hl]; trivial
  have hsp : (if false = true then some [C (A 0) (A 5)] else SkaModel.split c.need (C (A 0) (A 5))) =
      some [A 5] := by
    rw [hn]; rfl
  have hm : minkF lib (A 0) 1 [] (C (A 0) (A 5)) b.fol = some (Tone.two []) := by
    rw [hf]; rfl
  exact not_contractFwd_of_selfCall_one (fun σ O st => execEntry_fall O st h0 h2 5 [] (A 0)) hm
    (hC _ hfit _ hsp).1

end

#check @dropCall
#check @dropCall_self
#check @oracleSteps_dropCall
#check @oracleFwd_dropCall
#check @not_contractFwd_of_selfCall
#check @not_contractFwd_of_selfCall_one
#check @execEntry_fall
#check @not_bellContract_fall
#print axioms not_contractFwd_of_selfCall
#print axioms not_contractFwd_of_selfCall_one
#print axioms not_bellContract_fall

end Glue
end SkaModel
end Formalization
