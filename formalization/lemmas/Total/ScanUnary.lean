import lemmas.Total.ScanTab
import lemmas.Total.Inlined

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+compile-unary` returns on the table that the scan leaves (track TOT, run fourteen)

`scanTab L fl cole` is the table the driver reads off a state `L : LongB M` of the scan: `code` and `calls` are those
of `code.long-ska`, `fl` the flags (the model `LongB` has none: (T-FLAG) stays a premise), and NO hot jet
(`jets-hot` is the empty map at every core the top statement reaches: it is written by the `%jets` poke alone, and
`Outer` admits `%full` and `%fast` only; the ruling of the coordinator, run fourteen).

`compileUnaryScan_ret` is `compileUnaryTop_ret` of `Inlined.lean` on that table, with the clauses of the table
that the scan proves taken from `InvB` and `CallsCover` (`ScanTab.lean`): (T-A10), (T-CLOSED), (T-CLOSED-M),
(T-LESS), (CALLS-SELF); (T-HOT) is vacuous.  What is left, each named:

* (T-FLAG), OURS: every bell of the code table has its flags;
* (T-RANK) `AskRank`, OURS;
* (S-CLASS), OURS: the SCC of a member of an SCC is that SCC;
* (T-SCC-CODE), OURS: the members of the SCC of a bell of the code table are bells of the code table;
* (SOFT-RET): the other track's debt;
* the needs of the cache of the start are strictly normal.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake

variable {M : Type → Type → Type} [Treap M]

/-- **The table of the driver, read off a state of the scan**: no hot jet. -/
def scanTab (L : LongB M) (fl : Bell → Option Bool) (cole : Bell → Option Noun) : Drv.Tab where
  code := realOf L.code
  inl := fun _ => Option.none
  flag := fl
  cole := cole
  hot := fun _ => Option.none
  calls := fun b => ((Treap.get L.code b).map fun e => (Treap.tap e.calls).map Prod.fst).getD []

theorem capeNorm_of_norm : ∀ {c : Cape}, NormCape c → capeNorm c = true
  | Cape.yes, _ => rfl
  | Cape.no, _ => rfl
  | Cape.cell h t, hn => by
    obtain ⟨h1, h2, h3⟩ := hn
    simp [capeNorm, h1, capeNorm_of_norm h2, capeNorm_of_norm h3]

theorem sockNorm_of_norm : ∀ {s : Sock}, NormSock s → Drv.sockNorm s = true
  | Sock.void, _ => rfl
  | Sock.mk _ _, hn => capeNorm_of_norm hn

/-- **`TabS` of the table of a scan** (run twenty-six): it has no hot jet, and (CAPE-NORM) of its bells is the
clause `bellNorm` of `InvB`. -/
theorem scan_tabS {lib : Lib} {L : LongB M} (hI : InvB lib L) (fl : Bell → Option Bool)
    (cole : Bell → Option Noun) (S : Bell → List Bell × List Bell) (rk : Bell → Nat) :
    TabS (withInl (scanTab L fl cole) S rk) :=
  { hot := ⟨fun b nd h => by simp [withInl, scanTab] at h, fun b nd h => by simp [withInl, scanTab] at h⟩
    norm := fun b m h => sockNorm_of_norm (hI.bellNorm b m h) }

/-- **`+compile-unary` returns at every `func` of the code table that the scan leaves.** -/
theorem compileUnaryScan_ret {lib : Lib} {L : LongB M} (hI : InvB lib L) (hcov : CallsCover L.code)
    {fl : Bell → Option Bool} {cole : Bell → Option Noun} {scc : Bell → List Bell} {rk : Bell → Nat}
    (hflag : ∀ b m, realOf L.code b = some m → ∃ pu, fl b = some pu)
    (hr : AskRank (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk)
      (sccOrd (scanTab L fl cole) scc) rk)
    (hcls : ∀ b k, k ∈ scc b → scc k = scc b)
    (hcode : ∀ b, (∃ m, realOf L.code b = some m) → ∀ x, x ∈ scc b → ∃ m, realOf L.code x = some m)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) →
      SoftRet (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk) (scc b))
    {func : Bell} {nm : Nomm} (hfunc : realOf L.code func = some nm) {n : Nat} (hn : rk func ≤ n) (c : Drv.Cache)
    (log : List Drv.Ev) (hc : NaryOK c.nary) (hco : Drv.CacheOK c) :
    ∃ fuel r, ∀ j,
      Drv.compileAll (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk) (fuel + j)
          (planU (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk)
            (sccOrd (scanTab L fl cole) scc) n func) c log = some r ∧
        (Drv.compileUnary (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk) (fuel + j) (scc func)
          ((orderM (scanTab L fl cole) (scc func)).getD []) func r.1 r.2).isSome = true := by
  have ht : TabOK (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk) :=
    { a10 := scan_a10 hI
      closed := fun b m hb k hk => scan_closed hI b m hb k (infoB_sub_callB _ _ hk)
      flag := hflag
      less := scan_less hI
      hot := fun b nd h => by simp [withInl, scanTab] at h }
  have hi : InlOK (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) :=
    { cls := fun b k hk => hcls b k hk
      self := by
        intro b m hb hin
        have hb' : (Treap.get L.code b).map (·.nomm) = some m := hb
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb'
        show b ∈ ((Treap.get L.code b).map fun e => (Treap.tap e.calls).map Prod.fst).getD []
        rw [he]
        exact (mem_tap_keys e.calls b).mpr (scan_self hcov b e he hin)
      closed := scan_closed hI }
  exact compileUnaryTop_ret ht hr hi hcode hsoft hfunc hn c log hc (scan_tabS hI _ _ _ _) hco

end Formalization.SkaModel.Total
