import proofs.Sound.Compile.FinMono

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (PROG), the definitions: the compiled program

Every per-function law ((FIN) = `FinAt`) is stated for an ORACLE that answers the calls as Nock does.  The real
oracle of a program is the compiled code of its callees.  The oracle predicate of the laws is `OracleAt O code need
n k` (`proofs/Sound/Run/OracleAt.lean`): its clauses are restricted to the subjects that fit the bell and to the calls
that the reference runs with less than `n` fuel (by arguments, and the indirect calls) or less than `n + k` (by
subject).  A law over the oracles that are right at EVERY fuel would not give the recursion: a code that is a tail
call of its own bell satisfies it, and the program made of it returns at no depth.
-/


set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The subject that `+soft-cons` rebuilds; the oracle of the laws, by fuel

`Reb`, `Reb.refl`, `Reb.fits` (with `fitsCape_data`, `fitsCape_no`, `fits_hed_tel`, `fits_cell`), `OracleAt` and
`OracleAt.weaken` are in `proofs/Sound/Run/OracleAt.lean`, so that (RUN) can name them.  What reads `proofs/Sound/Run`
stays here: `Reb.sameOn`, `OracleOK.toAt`. -/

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

/-! `FinAt` is in `Fin.lean` and `FinMonoAt` in `FinMono.lean`, so that the theorems there can conclude them. -/

/-! ## 3. The compiled program and its oracle -/

/-- **The table of the compiled program**: the two caches of the state of the compiler, each with what a `%dire`
poke puts into it on demand (`+compiled-mono` and `+compiled-nary` answer from the cache or
compile and put).  `nary` is `nary.cache` (the straight by arguments of a bell, made by `member` of
`+compile-scc-in`), `mono` is `mono.cache` (the straight by subject, made by `+compile-unary`). -/
structure Prog where
  nary : Bell → Option (Straight TM)
  mono : Bell → Option (Straight TM)

end Formalization.SkaModel.RunSpec
