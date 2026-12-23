import lemmas.Total.FastPoke

/-!
# The scan stores the registrations with `new` emptied, as the Hoon does (track ST, run one, 2026-12-23)

`+ska-poke` writes `root`, `core`, `batt` and `arms` of the registrations into `jets.lon` (Hoon 1915 to 1921) and
hands `(flop new.regs)` to its caller in the product: the stored state has no `new`.  Until 2026-12-23 the scan of
the model (`scanX`, `lemmas/Total/ScanLoop.lean`) stored the registrations as the analysis leaves them, `new`
included: a value with no slot in the state's noun.  It was dead (every reader of the stored registrations goes
through `RegsX.fresh`), but no encoder of the state by the mold `long-ska` can be undone on such a state.

This file is the record that the change of the model touches nothing that a poke returns:

* `scanXOld`: the scan as it was;
* **`scanX_eq_old`**: the scan is the old scan with the stored registrations passed through `fresh`: the root
  bell, the long state, `call.cole`, the flags and the product's registrations are the same values;
* **`scanX_reads_fresh`**, **`fastPokeN_reads_fresh`**: the scan at the gate `jetX` and the `%fast` branch read the
  registrations of the state through `fresh` only, so they return the same from a state and from that state with
  `new` emptied (where `fresh` is idempotent: `XN.fresh` is, by `rfl`);
* **`scanX_stored_new`**: after the scan the stored `new` is `~` at `XN`.

By reading (a search of `lemmas/Total`, `lemmas/Fin`, `lemmas/Opt`, `lemmas/Bwd`, `lemmas/Top` at this head): the
field `reg` of a stored `JX` has no other reader in a definition than `scanX` (through `X.fresh j.reg`) and
`fastPokeN` (through `XN.fresh st.jets.reg`).
-/

set_option autoImplicit false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.PokeM Formalization.SkaModel.PokeF Formalization.Tarjan
open Formalization.SkaModel.Comp Formalization.Compiler Formalization.SkaModel.TotOpt
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck

variable {M : Type → Type → Type} [Treap M] {R H : Type}

/-- **The scan as it was before 2026-12-23**: the registrations stored as the analysis leaves them. -/
def scanXOld (env : Env R) (jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool) (fold frozen : Bool)
    (n : Nat) (bf : BEnv M → Nat) (X : RegsX R) (root : Ident) (L : LongB M) (j : JX M R) (hot : H) :
    Option (Bell × LongB M × JX M R × Noun) :=
  (skaPokeB env (jet hot j) fold frozen n bf root L (X.fresh j.reg)).bind fun r =>
    (newSccs (newCodeOf L.code r.2.1.code)).bind fun sccs =>
      (sccLoopT (realOf r.2.1.code) j.flags sccs).bind fun fl =>
        (coleUpdate (X.core r.2.2) (X.arms r.2.2) (fun _ _ => false) (newSeeks L.code r.2.1.code) j.cole).map
          fun cole => (r.1, r.2.1, ({ reg := r.2.2, cole := cole, flags := fl } : JX M R), X.new r.2.2)

/-- **The scan is the old scan with the stored registrations passed through `fresh`**: every other component of
what it returns, the product's registrations among them, is the same value. -/
theorem scanX_eq_old (env : Env R) (jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool)
    (fold frozen : Bool) (n : Nat) (bf : BEnv M → Nat) (X : RegsX R) (root : Ident) (L : LongB M) (j : JX M R)
    (hot : H) :
    scanX env jet fold frozen n bf X root L j hot =
      (scanXOld env jet fold frozen n bf X root L j hot).map fun r =>
        (r.1, r.2.1, ({ r.2.2.1 with reg := X.fresh r.2.2.1.reg } : JX M R), r.2.2.2) := by
  unfold scanX scanXOld
  cases skaPokeB env (jet hot j) fold frozen n bf root L (X.fresh j.reg) with
  | none => rfl
  | some r =>
    simp only [Option.bind_some]
    cases newSccs (newCodeOf L.code r.2.1.code) with
    | none => rfl
    | some sccs =>
      simp only [Option.bind_some]
      cases sccLoopT (realOf r.2.1.code) j.flags sccs with
      | none => rfl
      | some fl =>
        simp only [Option.bind_some]
        cases coleUpdate (X.core r.2.2) (X.arms r.2.2) (fun _ _ => false) (newSeeks L.code r.2.1.code) j.cole with
        | none => rfl
        | some cole => rfl

/-- **The scan at the gate `jetX` reads the registrations of the state through `fresh` only.** -/
theorem scanX_reads_fresh (env : Env R) (fold frozen : Bool) (n : Nat) (bf : BEnv M → Nat) (X : RegsX R)
    (root : Ident) (L : LongB M) (j : JX M R) (hot : H) (hX : X.fresh (X.fresh j.reg) = X.fresh j.reg) :
    scanX env (jetX X) fold frozen n bf X root L ({ j with reg := X.fresh j.reg } : JX M R) hot =
      scanX env (jetX X) fold frozen n bf X root L j hot := by
  unfold scanX
  simp only [hX]
  rfl

/-- **The `%fast` branch reads the registrations of the state through `fresh` only.** -/
theorem fastPokeN_reads_fresh (st : CSt M TM (JX M Regs) H (CRX M)) (reset : Bool) (p : Noun) :
    fastPokeN ({ st with jets := { st.jets with reg := XN.fresh st.jets.reg } } : CSt M TM (JX M Regs) H (CRX M))
      reset p = fastPokeN st reset p := rfl

/-- **After the scan the stored `new` is `~`** (at the readers `XN`). -/
theorem scanX_stored_new {env : Env Regs} {jet : H → JX M Regs → (Bell → Option Datum) → Regs → Bell → Bool}
    {fold frozen : Bool} {n : Nat} {bf : BEnv M → Nat} {root : Ident} {L : LongB M} {j : JX M Regs} {hot : H}
    {r : Bell × LongB M × JX M Regs × Noun} (h : scanX env jet fold frozen n bf XN root L j hot = some r) :
    r.2.2.1.reg.new = A 0 := by
  unfold scanX at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨x, -, sccs, -, fl, -, cole, -, rfl⟩ := h
  rfl

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.scanX_eq_old
#print axioms Formalization.SkaModel.Total.scanX_reads_fresh
#print axioms Formalization.SkaModel.Total.fastPokeN_reads_fresh
#print axioms Formalization.SkaModel.Total.scanX_stored_new
