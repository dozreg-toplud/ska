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

/-! ## 1. The subject that `+soft-cons` rebuilds -/

/-- **`y` is `x` rebuilt for the need `nd` under the sock `k`** (`+soft-cons`, Hoon 5808 to 5829; `subjectOf`,
`Run/RunSoft.lean`): at a leaf that the need does not have, the noun itself (a noun that was tried is whole in its
source) or the data of the sock there (Hoon 5820 to 5822: "the noun of its bell, which has what the bell knows,
and elsewhere what nothing reads"); at a pair, the noun whole or a cell of its halves rebuilt; elsewhere (a
register of the need, an atom where the need has a pair) the noun itself. -/
def Reb : NeedOrd → Sock → Noun → Noun → Prop
  | NeedOrd.none, k, x, y => y = x ∨ ∃ c d, k = Sock.mk c d ∧ y = d
  | NeedOrd.pair p q, k, Noun.cell a b, y =>
      y = C a b ∨ ∃ c e, y = C c e ∧ Reb p (So.hed k) a c ∧ Reb q (So.tel k) b e
  | NeedOrd.pair _ _, _, Noun.atom a, y => y = Noun.atom a
  | NeedOrd.this, _, x, y => y = x
  | NeedOrd.both _ _, _, x, y => y = x
  | NeedOrd.lax _ _, _, x, y => y = x

theorem Reb.refl : ∀ (nd : NeedOrd) (k : Sock) (x : Noun), Reb nd k x x
  | NeedOrd.none, _, _ => Or.inl rfl
  | NeedOrd.pair _ _, _, Noun.cell _ _ => Or.inl rfl
  | NeedOrd.pair _ _, _, Noun.atom _ => rfl
  | NeedOrd.this, _, _ => rfl
  | NeedOrd.both _ _, _, _ => rfl
  | NeedOrd.lax _ _, _, _ => rfl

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

/-- The data of a sock fits the sock when anything does. -/
theorem fitsCape_data : ∀ {c : Cape} {d x : Noun}, FitsCape c d x → FitsCape c d d
  | Cape.yes, _, _, _ => rfl
  | Cape.no, _, _, _ => trivial
  | Cape.cell _ _, _, _, h => by
    cases h with
    | inl h => exact Or.inl h
    | inr h =>
      obtain ⟨dh, dt, nh, nt, rfl, rfl, hh, ht⟩ := h
      exact Or.inr ⟨dh, dt, dh, dt, rfl, rfl, fitsCape_data hh, fitsCape_data ht⟩

theorem fitsCape_no : ∀ {c : Cape}, c.isNo = true → ∀ d n, FitsCape c d n
  | Cape.yes, h, _, _ => by simp [Cape.isNo] at h
  | Cape.no, _, _, _ => trivial
  | Cape.cell _ _, h, _, _ => Or.inl h

/-- The head of a cell that fits a sock fits the head of the sock, and so does the tail. -/
theorem fits_hed_tel {k : Sock} {a b : Noun} (h : SkaModel.Fits k (C a b)) :
    SkaModel.Fits (So.hed k) a ∧ SkaModel.Fits (So.tel k) b := by
  cases k with
  | void => exact h.elim
  | mk c d =>
    cases c with
    | no => exact ⟨trivial, trivial⟩
    | yes =>
      have h' : C a b = d := h
      subst h'
      exact ⟨rfl, rfl⟩
    | cell ch ct =>
      cases d with
      | atom n => exact ⟨trivial, trivial⟩
      | cell dh dt =>
        cases h with
        | inl h =>
          have h2 : ch.isNo = true ∧ ct.isNo = true := by simpa using h
          exact ⟨fitsCape_no h2.1 _ _, fitsCape_no h2.2 _ _⟩
        | inr h =>
          obtain ⟨dh', dt', nh, nt, e1, e2, hh, ht⟩ := h
          cases e1; cases e2
          exact ⟨hh, ht⟩

/-- A cell of nouns that fit the halves of a sock fits the sock, when some cell does. -/
theorem fits_cell {k : Sock} {a b c e : Noun} (h : SkaModel.Fits k (C a b)) (hc : SkaModel.Fits (So.hed k) c)
    (he : SkaModel.Fits (So.tel k) e) : SkaModel.Fits k (C c e) := by
  cases k with
  | void => exact h.elim
  | mk cp d =>
    cases cp with
    | no => exact trivial
    | yes =>
      have h' : C a b = d := h
      subst h'
      have hc' : c = a := hc
      have he' : e = b := he
      subst hc'; subst he'
      rfl
    | cell ch ct =>
      cases h with
      | inl h => exact Or.inl h
      | inr h =>
        obtain ⟨dh, dt, nh, nt, e1, e2, _, _⟩ := h
        subst e1
        exact Or.inr ⟨dh, dt, c, e, rfl, rfl, hc, he⟩

/-- **A rebuilt subject fits the sock** when the subject does. -/
theorem Reb.fits : ∀ {nd : NeedOrd} {k : Sock} {x y : Noun}, SkaModel.Fits k x → Reb nd k x y → SkaModel.Fits k y
  | NeedOrd.none, k, x, y, hx, h => by
    cases h with
    | inl h => subst h; exact hx
    | inr h =>
      obtain ⟨c, d, rfl, rfl⟩ := h
      exact fitsCape_data hx
  | NeedOrd.pair p q, k, Noun.cell a b, y, hx, h => by
    cases h with
    | inl h => subst h; exact hx
    | inr h =>
      obtain ⟨c, e, rfl, hc, he⟩ := h
      obtain ⟨ha, hb⟩ := fits_hed_tel hx
      exact fits_cell hx (Reb.fits ha hc) (Reb.fits hb he)
  | NeedOrd.pair _ _, _, Noun.atom _, _, hx, h => by
    have h' : _ = Noun.atom _ := h
    subst h'; exact hx
  | NeedOrd.this, _, _, _, hx, h => by
    have h' : _ = _ := h
    subst h'; exact hx
  | NeedOrd.both _ _, _, _, _, hx, h => by
    have h' : _ = _ := h
    subst h'; exact hx
  | NeedOrd.lax _ _, _, _, _, hx, h => by
    have h' : _ = _ := h
    subst h'; exact hx

/-! ## 2. The oracle of the laws, by fuel -/

/-- **The oracle answers as the reference, below a fuel.**  The clauses of `OracleOK`, restricted: (i) to the
subjects that fit the bell; (ii) to the scry gate `0`; (iii) to the calls by arguments and the indirect calls that
the reference runs with less than `n` fuel, and the calls by subject that it runs with less than `n + k`.

* `args`: the first half of the first clause of `OracleOK`.
* `subj`: (ORACLE-S), `OracleSub`: the code by subject on every subject that fits.
* `soft`: `OracleBlind` (a) with `OracleSub`, on the pairs that are asked: the code by subject on the subject `y`
  that `+soft-cons` rebuilds of `x` (`Reb`) answers as the reference on `x`.
* `nok`: the second clause of `OracleOK`.
* `trace`: `OracleBlind` (b), as it is: at every gate, on every call. -/
structure OracleAt (O : Oracle σ) (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (n k : Nat) :
    Prop where
  args : ∀ st b nm x vals t r m, m < n → code b = some nm → SkaModel.Fits b.less x →
    (need b).bind (fun nd => split nd x) = some vals → nommF libT (A 0) code m t x nm = some r →
    sameAnswer (O.call st b false vals t (A 0)) (some (r, st))
  subj : ∀ st b nm x t r m, m < n + k → code b = some nm → SkaModel.Fits b.less x →
    nommF libT (A 0) code m t x nm = some r → sameAnswer (O.call st b true [x] t (A 0)) (some (r, st))
  soft : ∀ st b nm nd x y t r m, m < n + k → code b = some nm → need b = some nd →
    SkaModel.Fits b.less x → Reb nd b.less x y →
    nommF libT (A 0) code m t x nm = some r → sameAnswer (O.call st b true [y] t (A 0)) (some (r, st))
  nok : ∀ st u f r m, m < n → minkF libT (A 0) m [] u f = some r → O.nok st u f (A 0) = some (r, st)
  trace : ∀ st b m vals t t' gul, t.map blurFrame = t'.map blurFrame →
    sameAnswer (O.call st b m vals t gul) (O.call st b m vals t' gul)

/-- A smaller fuel, a smaller bound of the calls by subject: a weaker predicate. -/
theorem OracleAt.weaken {O : Oracle σ} {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {n k n' k' : Nat}
    (h : OracleAt O code need n k) (hn : n' ≤ n) (hk : n' + k' ≤ n + k) : OracleAt O code need n' k' where
  args := fun st b nm x vals t r m hm => h.args st b nm x vals t r m (by omega)
  subj := fun st b nm x t r m hm => h.subj st b nm x t r m (by omega)
  soft := fun st b nm nd x y t r m hm => h.soft st b nm nd x y t r m (by omega)
  nok := fun st u f r m hm => h.nok st u f r m (by omega)
  trace := h.trace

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

/-- **(FIN) at one straight, the oracle by fuel.**  `Fin` (`Fin.lean`) with `OracleAt O code need fuel 1` in place
of `OracleOK O code env.need`: the oracle is asked to be right only on the calls by arguments that the reference
runs with less than `fuel`, and on the calls by subject that it runs with `fuel` or less (the fall of
`+coerce-soft` calls the bell itself by subject on the subject of the run: `slackOf false` = 1). -/
def FinAt (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM) :
    Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (vals : List Noun) (fuel : Nat),
    OracleAt O code need fuel 1 → Fits code nm subj → SkaModel.Fits b.less subj →
    (nommF libT (A 0) code fuel trace subj nm).isSome = true →
    split str.need subj = some vals →
    blur ((execEntry libT O st str vals trace (A 0)).map (·.1)) = blur (nommF libT (A 0) code fuel trace subj nm)

/-- **(FIN) at `mono` `&`, the oracle by fuel.**  `FinMono` (`FinMono.lean`) with `OracleAt O code need fuel 0`:
the code by subject has no fall (`slackOf true` = 0). -/
def FinMonoAt (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (nm : Nomm) (str : Straight TM) : Prop :=
  str.need = NeedOrd.this ∧
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (fuel : Nat),
    OracleAt O code need fuel 0 → Fits code nm subj →
    (nommF libT (A 0) code fuel trace subj nm).isSome = true →
    blur ((execEntry libT O st str [subj] trace (A 0)).map (·.1)) = blur (nommF libT (A 0) code fuel trace subj nm)

/-- The law by fuel implies the law as it was. -/
theorem finAt_fin {env : CallEnv} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm} {str : Straight TM}
    (h : FinAt env.need code b nm str) : Fin env code b nm str :=
  fun O st trace subj vals fuel hO => h O st trace subj vals fuel (hO.toAt fuel 1)

theorem finMonoAt_finMono {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm} {str : Straight TM}
    (h : FinMonoAt env.need code nm str) : FinMono env code nm str :=
  ⟨h.1, fun O st trace subj fuel hO => h.2 O st trace subj fuel (hO.toAt fuel 0)⟩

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
