import lemmas.Fin.FinMono

/-! # (PROG), the definitions: the oracle of the laws by fuel, the compiled program and its oracle
(track FIN, run six, 2026-12-20)

Every per-function law of the track ((FIN) = `Fin`, `FinMono`) is stated for an ORACLE that answers the calls as
Nock does (`OracleOK`, `Run/LawRun.lean`).  The real oracle of a program is the compiled code of its callees.  Two
findings of this run (`FinOracleGap.lean`; report sections 32, 33) say that `OracleOK` cannot be that oracle's
predicate:

1. `OracleOK` has no model on a table with a baked part that the nomm reads (`not_oracleOK`): its first clause
   is not restricted to the subjects that fit the bell, and the need of a callee is the baked need.
2. The recursion does not follow from laws that quantify over the oracles that are right at EVERY fuel
   (`fin_selfcall`, `prog_selfcall`): a code that is a tail call of its own bell satisfies `Fin`, and the program
   made of it returns at no depth.  The law must bound the oracle by the fuel, as `ContractFwdAt`
   (`Ska/Contract.lean`) does with `OracleFwdAt lib Inv ν O n k`.

So the oracle predicate of the laws is `OracleAt O code need n k` here: the clauses of `OracleOK`, each restricted
to the subjects that fit the bell, to the scry gate `0` (the laws are at that gate), and to the calls that the
reference runs with less than `n` fuel (by arguments, and the indirect calls) or less than `n + k` (by subject).
`FinAt` and `FinMonoAt` are `Fin` and `FinMono` with `OracleAt O code need fuel 1` and `.. fuel 0` in place of
`OracleOK O code env.need`.  `OracleOK` implies `OracleAt` at every `n` and `k` (`OracleOK.toAt`), so the new laws
imply the old ones (`finAt_fin`, `finMonoAt_finMono`). -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The subject that `+soft-cons` rebuilds; the oracle of the laws, by fuel

`Reb`, `Reb.refl`, `Reb.fits` (with `fitsCape_data`, `fitsCape_no`, `fits_hed_tel`, `fits_cell`), `OracleAt` and
`OracleAt.weaken` moved to `lemmas/Run/OracleAt.lean` on 2026-12-20 (run seven), the same text and names, so that
(RUN) can name them.  What reads `lemmas/RunS` stays here: `Reb.sameOn`, `OracleOK.toAt`. -/

/-- A rebuilt subject has the parts of the subject at the need. -/
theorem Reb.sameOn : ∀ {nd : NeedOrd} {k : Sock} {x y : Noun}, Reb nd k x y → sameOn nd x y = true
  | NeedOrd.none, _, _, _, _ => rfl
  | NeedOrd.pair p q, k, Noun.cell a b, y, h => by
    cases h with
    | inl h => subst h; exact sameOn_refl _ _
    | inr h =>
      obtain ⟨c, e, rfl, hc, he⟩ := h
      show (RunSpec.sameOn p a c && RunSpec.sameOn q b e) = true
      rw [Reb.sameOn hc, Reb.sameOn he]
      rfl
  | NeedOrd.pair _ _, _, Noun.atom _, _, h => by
    have h' : _ = Noun.atom _ := h
    subst h'; exact sameOn_refl _ _
  | NeedOrd.this, _, _, _, h => by
    have h' : _ = _ := h
    subst h'; exact sameOn_refl _ _
  | NeedOrd.both _ _, _, _, _, h => by
    have h' : _ = _ := h
    subst h'; exact sameOn_refl _ _
  | NeedOrd.lax _ _, _, _, _, h => by
    have h' : _ = _ := h
    subst h'; exact sameOn_refl _ _

/-- **`OracleOK` is `OracleAt` at every fuel**: the new predicate asks less of the oracle. -/
theorem OracleOK.toAt {O : Oracle σ} {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}
    (h : OracleOK O code need) (n k : Nat) : OracleAt O code need n k where
  args := fun st b nm x vals t r m _ hb _ hv hr => (h.1 st b nm x vals t (A 0) r m hb hv hr).1
  subj := fun st b nm x t r m _ hb hx hr => h.2.2.2 st b nm x t (A 0) r m hb hx hr
  soft := fun st b nm nd x y t r m _ hb hn hx hxy hr =>
    sameAnswer_trans (sameAnswer_symm (h.2.2.1.1 st b nd x y t (A 0) hn hxy.sameOn))
      (h.2.2.2 st b nm x t (A 0) r m hb hx hr)
  nok := fun st u f r m _ hm => h.2.1 st u f (A 0) r m hm
  trace := h.2.2.1.2

/-! `FinAt` is in `Fin.lean` and `FinMonoAt` in `FinMono.lean` since run seven (the same text), so that the tops of
the track can conclude them. -/

/-- The law by fuel implies the law as it was. -/
theorem finAt_fin {env : CallEnv} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm} {str : Straight TM}
    (h : FinAt env.need code b nm str) : Fin env code b nm str :=
  fun O st trace subj vals fuel hO => h O st trace subj vals fuel (hO.toAt fuel 1)

theorem finMonoAt_finMono {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm} {str : Straight TM}
    (h : FinMonoAt env.need code nm str) : FinMono env code nm str :=
  ⟨h.1, fun O st trace subj fuel hO => h.2 O st trace subj fuel (hO.toAt fuel 0)⟩

/-- What the tops conclude at `mono` `|` (`FinAtS`) implies the law as it was: `OracleOK` holds `OracleSame` (its
clause (a) of `OracleBlind`). -/
theorem finAtS_fin {env : CallEnv} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm} {str : Straight TM}
    (h : FinAtS env.need code b nm str) : Fin env code b nm str :=
  fun O st trace subj vals fuel hO => h O st trace subj vals fuel (hO.toAt fuel 1) hO.2.2.1.1

/-! ## 3. The compiled program and its oracle -/

/-- **The table of the compiled program**: the two caches of the state of the compiler, each with what a `%dire`
poke puts into it on demand (Hoon 9733 to 9750: `+compiled-mono` and `+compiled-nary` answer from the cache or
compile and put).  `nary` is `nary.cache` (the straight by arguments of a bell, made by `member` of
`+compile-scc-in`), `mono` is `mono.cache` (the straight by subject, made by `+compile-unary`). -/
structure Prog where
  nary : Bell → Option (Straight TM)
  mono : Bell → Option (Straight TM)

/-- The code that a call runs: `%dire` (Hoon 9877 to 9883) answers a call by subject with `+compiled-mono` and a
call by arguments with `+compiled-nary`. -/
def Prog.pick (P : Prog) (b : Bell) : Bool → Option (Straight TM)
  | true => P.mono b
  | false => P.nary b

/-- `+callee-need` (Hoon 4575): the need of the straight by arguments. -/
def Prog.need (P : Prog) (b : Bell) : Option NeedOrd := (P.nary b).map (·.need)

/-- **The oracle of the compiled program, at a depth.**  A call op by arguments (`%cal`, `%caf`, `%cam`, `%jmp`,
`%jmf`: `O.call st a false vals`) runs the straight by arguments of the callee, a call op by subject (`%csl`,
`%csf`, `%csm`, `%jsp`, `%jsf`: `O.call st a true [x]`) its straight by subject, each entered at block 0
(`execEntry`) with the oracle of the depth below for the calls inside.  At depth 0 no call returns.  The indirect
call is the parameter `nk`; the oracle has no state. -/
def progO (P : Prog) (nk : Noun → Noun → Noun → Option Tone) : Nat → Oracle Unit
  | 0 => ⟨fun _ _ _ _ _ _ => Option.none, fun st u f gul => (nk u f gul).map fun r => (r, st)⟩
  | d + 1 =>
    ⟨fun st b m vals t gul => (P.pick b m).bind fun c => execEntry libT (progO P nk d) st c vals t gul,
     fun st u f gul => (nk u f gul).map fun r => (r, st)⟩

theorem progO_nok (P : Prog) (nk : Noun → Noun → Noun → Option Tone) (d : Nat) (st : Unit) (u f gul : Noun) :
    (progO P nk d).nok st u f gul = (nk u f gul).map fun r => (r, st) := by
  cases d <;> rfl

theorem progO_call (P : Prog) (nk : Noun → Noun → Noun → Option Tone) (d : Nat) (st : Unit) (b : Bell) (m : Bool)
    (vals : List Noun) (t : Trace) (gul : Noun) :
    (progO P nk (d + 1)).call st b m vals t gul =
      (P.pick b m).bind fun c => execEntry libT (progO P nk d) st c vals t gul := rfl

end Formalization.SkaModel.RunSpec
