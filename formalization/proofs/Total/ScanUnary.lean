import proofs.Total.ScanTab
import proofs.Total.Inlined

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+compile-unary` returns on the table that the scan leaves

`scanTab L fl cole` is the table the driver reads off a state `L : LongB M` of the scan: `code` and `calls` are those
of `code.long-ska`, `fl` the flags (the model `LongB` has none: (T-FLAG) stays a premise), and NO hot jet (`jets-hot`
is the empty map at every core the final theorem's statement reaches: it is written by the `%jets` poke alone, and
`Outer` admits `%full` and `%fast` only).

`+compile-unary` returns on a table with some clauses.  Here the clauses that the scan proves are taken from `InvB`
and `CallsCover` (`ScanTab.lean`): (T-A10), (T-CLOSED), (T-CLOSED-M),
(T-LESS), (CALLS-SELF); (T-HOT) is vacuous.  The other clauses are statements of this proof about the table and the
model, not about the text of the Hoon, except (SOFT-RET):

* (T-FLAG): every bell of the code table has its flags;
* (T-RANK) `AskRank`;
* (S-CLASS): the SCC of a member of an SCC is that SCC;
* (T-SCC-CODE): the members of the SCC of a bell of the code table are bells of the code table;
* (SOFT-RET): `+soft-done` returns (`softRet_of`, `SoftRetFold.lean`);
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
def scanTab (L : LongB M) (fl : Bell → Option Bool) (cole : Bell → Option Ring)
    (held : Bell → Cape × Cape) : Drv.Tab where
  code := realOf L.code
  inl := fun _ => Option.none
  flag := fl
  cole := cole
  hot := fun _ => Option.none
  calls := fun b => ((Treap.get L.code b).map fun e => (Treap.tap e.calls).map Prod.fst).getD []
  held := held

theorem capeNorm_of_norm : ∀ {c : Cape}, NormCape c → capeNorm c = true
  | Cape.yes, _ => rfl
  | Cape.no, _ => rfl
  | Cape.cell h t, hn => by
    obtain ⟨h1, h2, h3⟩ := hn
    simp [capeNorm, h1, capeNorm_of_norm h2, capeNorm_of_norm h3]

theorem sockNorm_of_norm : ∀ {s : Sock}, NormSock s → Drv.sockNorm s = true
  | Sock.void, _ => rfl
  | Sock.mk _ _, hn => capeNorm_of_norm hn

/-- **`TabS` of the table of a scan**: it has no hot jet, and (CAPE-NORM) of its bells is the clause `bellNorm` of
`InvB`. -/
theorem scan_tabS {lib : Lib} {L : LongB M} (hI : InvB lib L) (fl : Bell → Option Bool)
    (cole : Bell → Option Ring) (S : Bell → List Bell × List Bell) (rk : Bell → Nat) :
    TabS (withInl (scanTab L fl cole held) S rk) :=
  { hot := ⟨fun b nd h => by simp [withInl, scanTab] at h, fun b nd h => by simp [withInl, scanTab] at h⟩
    norm := fun b m h => sockNorm_of_norm (hI.bellNorm b m h) }

end Formalization.SkaModel.Total
