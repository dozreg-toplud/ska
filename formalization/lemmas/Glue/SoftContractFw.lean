import lemmas.Ska.Statements
import lemmas.Glue.SoftContractPess

/-!
# S4's witness under the contract with the calls by subject one fuel ahead (track S5)

Track S4 (`Glue/SoftContractPess.lean`) found that `softPess` was false as formalized wherever a
pessimized straight with tries meets a subject that fails a try: the fall of `+coerce-soft` calls
THE BELL ITSELF BY SUBJECT, with no Nock step before, while `ContractFwd` at fuel `n` grants an
oracle that answers only the calls `+mink` answers with less than `n` fuel.  Track S5 stated the
framework change here, beside the top; track S6 adopted it (option A2): `OracleFwdAt`,
`ContractFwdAt`, `slackOf`, `BellContractAt` and their conversions are in `Ska/Contract.lean`,
`Sound.dire_code` asks `BellContractAt`, and `interp_fwd_at` / `interp_fwd_of_at` (two levels of
calls per fuel) are in `Ska/Theorems.lean`.  What stays here is the positive side of S4's witness:

* **`contractFwdAt_of_selfCall`**, **`contractBwd_of_selfCall`**: a run that is, under every oracle,
  the oracle's answer to the bell by subject on a subject `s'` meets the new contract at slack `1`.
* **`bellContractAt_fall`**: the code of S4's witness (a straight whose atom-side fall conses the
  subject back and calls its bell by subject, on the bell of `[0 6]` that knows nothing; S4's
  `not_bellContract_fall` shows that it fails `BellContract`) MEETS `BellContractAt`, given that the
  needs know the bell's code by subject (`N b true ≠ none`: the code calls it).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock

/-! ## S4's witness meets the new contract -/

section
variable {Map : Type → Type} [HoonMap Map]

/-- **A run that is its bell's call by subject meets the new forward contract at slack `1`**: the
positive mirror of S4's `not_contractFwd_of_selfCall`.  If the run of `c` on `args` is, under every
oracle, the oracle's answer to `b` by subject on `[s']`, where `s'` fits `b` and `+mink` computes on
`[s' b.fol]` what it computes on `[s b.fol]` with the same fuel, and the needs know `b` by subject,
then `ContractFwdAt` at `1` holds: the oracle answers the call at the fuel of the whole.  At the fall
of `+coerce-soft`, `s'` is `+soft-cons` of the registers: `s` where the pessimized need reads it,
the bell's knowledge elsewhere. -/
theorem contractFwdAt_of_selfCall {lib : Lib} {N : Needs} {c : Straight Map} {s s' : Noun}
    {args : List Noun} {b : Bell} {nd : NeedOrd}
    (hrun : ∀ (σ : Type) (O : Oracle σ) (st : σ) (t : Trace) (gul : Noun),
      execEntry lib O st c args t gul = O.call st b true [s'] t gul)
    (hfit : Fits b.less s') (hN : N b true = some nd)
    (hmk : ∀ gul n tm r, minkF lib gul n tm s b.fol = some r → minkF lib gul n tm s' b.fol = some r) :
    ContractFwdAt lib N 1 s b.fol args c := by
  intro σ Inv ν O n gul ti tm r hNi _ hF hm st hI htr
  rw [hrun]
  exact hF.call st b true [s'] ti tm gul s' n r hI (by simp) hfit
    (by simp [argsFor, hNi st hI b true nd hN]) htr (hmk gul n tm r hm)

/-- **The backward half at such a run**: what the oracle answers, `+mink` returns on `[s' b.fol]`,
hence on `[s b.fol]` when it returns there what it returns on `[s' b.fol]`. -/
theorem contractBwd_of_selfCall {lib : Lib} {N : Needs} {c : Straight Map} {s s' : Noun}
    {args : List Noun} {b : Bell} {nd : NeedOrd}
    (hrun : ∀ (σ : Type) (O : Oracle σ) (st : σ) (t : Trace) (gul : Noun),
      execEntry lib O st c args t gul = O.call st b true [s'] t gul)
    (hfit : Fits b.less s') (hN : N b true = some nd)
    (hmk : ∀ gul tm r, Mink lib gul tm s' b.fol r → Mink lib gul tm s b.fol r) :
    ContractBwd lib N s b.fol args c := by
  intro σ Inv ν O gul ti tm hNi _ hB st ton st' hI htr he
  rw [hrun] at he
  obtain ⟨r, hr, hrel⟩ := hB.call st b true [s'] ti gul ton st' hI he s' tm hfit
    (by simp [argsFor, hNi st hI b true nd hN]) htr
  exact ⟨r, hmk gul tm r hr, hrel⟩

/-- **The run of the cell side** of S4's pessimized finish of `[0 6]` (`pesS`): block `0` finds a
cell in register `0` and goes to `4`, which takes it apart (`hed 0 6`, `tal 0 5`); `3` and `1` move
the head to the end.  Entered with `[[p q]]`, the code returns `p`. -/
theorem execEntry_cellSide {lib : Lib} {σ : Type} (O : Oracle σ) (st : σ) {c : Straight Map}
    (h0 : HoonMap.get c.blocks 0 = some ⟨[], [], Termin.clq 0 ⟨[], 4⟩ ⟨[], 2⟩⟩)
    (h4 : HoonMap.get c.blocks 4 = some ⟨[], [Pole.hed 0 6, Pole.tal 0 5], Termin.hop ⟨[], 3⟩⟩)
    (h3 : HoonMap.get c.blocks 3 = some ⟨[], [Pole.mov 6 2], Termin.hop ⟨[], 1⟩⟩)
    (h1 : HoonMap.get c.blocks 1 = some ⟨[], [Pole.mov 2 1], Termin.don 1⟩)
    (p q : Noun) (t : Trace) (gul : Noun) :
    execEntry lib O st c [C p q] t gul = some (Tone.zero p, st) := by
  simp only [execEntry, h0, Option.bind_some]
  repeat (rw [execBlob]; simp [read, regsOf, regsFrom, HoonMap.get_put, execPole, localPole, store, move,
    h1, h3, h4])

theorem axisPath_six : axisPath 6 = some [true, false] := by decide

theorem minkF_slot6_cell {lib : Lib} {gul : Noun} (n : Nat) (t : Trace) (x p q : Noun) :
    minkF lib gul (n + 1) t (C x (C p q)) (C (A 0) (A 6)) = some (Tone.zero p) := by
  simp [minkF, minkStep, slot?, axisPath_six, slotAtPath]

theorem minkF_slot6_atom {lib : Lib} {gul : Noun} (n : Nat) (t : Trace) (x : Noun) (a : Nat) :
    minkF lib gul (n + 1) t (C x (A a)) (C (A 0) (A 6)) = some (Tone.two t) := by
  simp [minkF, minkStep, slot?, axisPath_six, slotAtPath]

/-- **S4's witness MEETS `BellContractAt`** (it fails `BellContract`: `not_bellContract_fall`).  A
straight with S4's fall (block `2`: the constant head `0`, the subject consed back, `b` called by
subject) and the cell side of `execEntry_cellSide`, at the need `[~ this]`, of a bell that knows
nothing and whose formula is `[0 6]`: on `[x y]` with `y` a cell the code returns the head of `y`;
with `y` an atom it is the oracle's answer to `b` by subject on `[0 y]`, which `+mink` crashes with
fuel `1`, as it crashes `[x y]`; the oracle of `ContractFwdAt` at slack `1` answers it at every fuel
`n ≥ 1` (the needs know `b` by subject: `N b true = some nd`). -/
theorem bellContractAt_fall {lib : Lib} {N : Needs} {c : Straight Map} {b : Bell} {d : Noun} {nd : NeedOrd}
    (hl : b.less = Sock.mk Cape.no d) (hf : b.fol = C (A 0) (A 6))
    (hn : c.need = NeedOrd.pair NeedOrd.none NeedOrd.this)
    (h0 : HoonMap.get c.blocks 0 = some ⟨[], [], Termin.clq 0 ⟨[], 4⟩ ⟨[], 2⟩⟩)
    (h1 : HoonMap.get c.blocks 1 = some ⟨[], [Pole.mov 2 1], Termin.don 1⟩)
    (h2 : HoonMap.get c.blocks 2 = some ⟨[], [Pole.imm (A 0) 3, Pole.con 3 0 4], Termin.jsp b 4⟩)
    (h3 : HoonMap.get c.blocks 3 = some ⟨[], [Pole.mov 6 2], Termin.hop ⟨[], 1⟩⟩)
    (h4 : HoonMap.get c.blocks 4 = some ⟨[], [Pole.hed 0 6, Pole.tal 0 5], Termin.hop ⟨[], 3⟩⟩)
    (hN : N b true = some nd) :
    BellContractAt lib N b false c := by
  intro s _ args ha
  simp only [Bool.false_eq_true, if_false, hn] at ha
  cases s with
  | atom _ => simp [SkaModel.split] at ha
  | cell x y =>
  simp only [SkaModel.split, Option.bind_some, List.nil_append, Option.some.injEq] at ha
  subst ha
  have hfit0 : ∀ a : Nat, Fits b.less (C (A 0) (A a)) := fun _ => by rw [hl]; trivial
  have hargs0 : ∀ (M : Needs) (a : Nat), N ≤ M → argsFor M b true (C (A 0) (A a)) = some [C (A 0) (A a)] :=
    fun M a hle => by simp [argsFor, hle b true nd hN]
  refine ⟨?_, ?_⟩
  · intro σ Inv ν O n gul ti tm r hNi _ hF hm st hI htr
    cases n with
    | zero => simp [minkF] at hm
    | succ n =>
    rw [hf] at hm
    cases y with
    | cell p q =>
      rw [minkF_slot6_cell] at hm
      cases hm
      exact ⟨Tone.zero p, st, execEntry_cellSide O st h0 h4 h3 h1 p q ti gul, ToneRel.zero p⟩
    | atom a =>
      rw [minkF_slot6_atom] at hm
      cases hm
      have hm' : minkF lib gul (n + 1) tm (C (A 0) (A a)) b.fol = some (Tone.two tm) := by
        rw [hf]; exact minkF_slot6_atom n tm _ a
      obtain ⟨ton, st', he, hrel⟩ := hF.call st b true [C (A 0) (A a)] ti tm gul (C (A 0) (A a)) (n + 1)
        (Tone.two tm) hI (by simp [slackOf]) (hfit0 a) (hargs0 _ a (hNi st hI)) htr hm'
      exact ⟨ton, st', by rw [execEntry_fall O st h0 h2 a ti gul]; exact he, hrel⟩
  · intro σ Inv ν O gul ti tm hNi _ hB st ton st' hI htr he
    rw [hf]
    cases y with
    | cell p q =>
      rw [execEntry_cellSide O st h0 h4 h3 h1 p q ti gul] at he
      cases he
      exact ⟨Tone.zero p, ⟨1, minkF_slot6_cell 0 tm x p q⟩, ToneRel.zero p⟩
    | atom a =>
      rw [execEntry_fall O st h0 h2 a ti gul] at he
      obtain ⟨r, ⟨k, hk⟩, hrel⟩ := hB.call st b true [C (A 0) (A a)] ti gul ton st' hI he (C (A 0) (A a)) tm
        (hfit0 a) (hargs0 _ a (hNi st hI)) htr
      rw [hf] at hk
      have hr : r = Tone.two tm := minkF_det lib gul hk (minkF_slot6_atom 0 tm _ a)
      subst hr
      exact ⟨Tone.two tm, ⟨1, minkF_slot6_atom 0 tm x a⟩, hrel⟩

end

#check @execEntry_cellSide
#check @contractFwdAt_of_selfCall
#check @contractBwd_of_selfCall
#print axioms contractFwdAt_of_selfCall
#print axioms contractBwd_of_selfCall
#check @bellContractAt_fall
#print axioms bellContractAt_fall

end Glue
end SkaModel
end Formalization
