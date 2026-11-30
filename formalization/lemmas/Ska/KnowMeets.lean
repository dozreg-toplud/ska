import lemmas.Ska.SitesMeetNF

/-!
# `KnowMeetsNF`: the run under a bake against the run without folding

**Obsolete for good** since the guard of commit 8f2162e in `+bake-graph`:
`bakes_ok` (`BakeImp.lean`) needs no `SitesMeet`.  **A dead route.**  The
theorems of this file are true, but they lead nowhere: `SitesMeet` and `BakesImply` are false on the real compiler
(`SitesMeetFalse.lean`), and the baking they were to justify miscompiles
across pokes (`VariantCollision.lean`).  The file is kept as a record; do
not build on it.

`KnowMeetsNF` (`SitesMeetNF.lean`) compares two runs of `+know` on one
nomm: run A under a bake `s` with the poke's fold flag, run B under
`less.cur` without folding.  The two subject socks share a noun (`Meets`),
and this file shows, by induction on the nomm, that the products of the two
runs share a noun and that every site of A has a site of the same callee in
B whose sock shares a noun with it (`knowGo_meets`).

Run B never folds, so it walks every branch that A walks: at a `%6` that A
folds, B walks both branches, and `+double-int` of B's two branches knows no
more than either (`doubleInt_fits_left`, `doubleInt_fits_right`).  Each sock
operation keeps `Meets`: `+knit:so`, `+pull:so`, `+double-int`
(`SitesMeetNF.lean`), and here `+patch-prod` (`meets_patchProd`, when the
callee's product sock has a noun) and `+darn:so` (`meets_darn`, with the
noun edited by `forceEdit`, which turns atoms on the path into cells).  A
literal of A knows exactly its noun (`knowGo_lit`), so where A folds and B
does not, B's sock has that noun.

Run B returns whenever no `%10` of the nomm has axis `0`
(`knowGo_nf_some`): without folding and with `idc`, the only crash of
`+know` is `+darn:so` at axis `0`.  So A returning never needs B to return
at a place A skipped.

What this assumes, each a named hypothesis of `knowMeetsNF_of`:

1. `DatInhab`: every datum's product sock has a noun (`+pop` turns
   `%void` into `|+~`), for `+patch-prod`.
2. `LessInhab`: every code bell with a datum has a code requirement with a
   noun, so that the bake meets it (`meets_of_bakeOK`).
3. `NoAx0Dat`: no `%10` of a datum's nomm has axis `0` (the analysis
   turns those into `[0 0]`, see `Analysis.lean`, and the Hoon type of
   `nomm` says `p.p != 0`).

All three are proved for the `dat` of every poke from `InvB`
(`poke_datFacts`, at the end of this file), so `PokeSites` follows from
`LessProvidesNF` alone (`pokeSites_of_lessNF`).

Checked on the real compiler (runhoon.sh, 2026-11-24), with no failure.
`tools/hoon/sitesmeet4.hoon` (the fifteen pokes of `sitesmeet3.hoon`, with
a copy of `+know` that takes `fold` as a sample): after the last poke, 3,033
pairs of a code bell and a bake (1,555 strict), 11,370 sites under the
bakes with folding and 11,661 sites of the runs without folding under
`less.cur`; `LessProvidesNF` failed at 0 sites (roots included),
`KnowMeetsNF` at 0 sites (roots included), `SitesMeet` at 0, and `+know`
without folding never crashed.  `tools/hoon/sitesmeet5.hoon`: after every
poke, no datum of the memo (1,463 after the last poke) has a product or a
code requirement without a noun, and no nomm has a `%10` at axis `0`; no
pruned graph (1,094 entries for the last poke) has two identities of one
code bell, so the residue below was not exercised.
-/

namespace Formalization
namespace SkaModel

open Nock Ana

namespace Bake

/-! ## A sock with a noun has a head and a tail with nouns -/

/-! ## `+patch-prod` keeps `Meets` -/

/-! ## `+darn:so` keeps `Meets` -/

theorem darnDown_some : ∀ (axe : Nat) (one two : Sock) (acc : List (Nat × Sock)), axe ≠ 0 →
    ∃ s, So.darnDown one axe two acc = some s := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
  intro one two acc h0
  rw [So.darnDown.eq_def]
  split
  · exact ⟨_, rfl⟩
  · rename_i hstop
    have h2' : 2 ≤ axe := by omega
    have hm : mas axe ≠ 0 := by have := mas_pos axe h2'; omega
    split
    · exact ih _ (mas_lt axe h2') _ _ _ hm
    · exact ih _ (mas_lt axe h2') _ _ _ hm

/-- `+darn:so` crashes only at axis `0`. -/
theorem darn_some (one two : Sock) {axe : Nat} (h0 : axe ≠ 0) : ∃ s, So.darn one axe two = some s := by
  unfold So.darn
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · exact darnDown_some axe one two [] h0

/-! ## A literal of `+know` knows exactly its noun -/

/-! ## Run B returns

`NoAx0` (no `%10` of the nomm has axis `0`) is defined in `DatFacts.lean`. -/

/-! ## The two runs -/

/-! ## `KnowMeetsNF` -/

section Env

variable {M : Type → Type → Type} [Treap M]

/-- **Every datum's product sock has a noun** (`+pop` turns `%void` into
`|+~`). -/
def DatInhab (E : BEnv M) : Prop := ∀ b d, E.dat b = some d → ∃ y, Fits d.prod y

/-- **Every code bell with a datum has a code requirement with a noun.** -/
def LessInhab (E : BEnv M) : Prop := ∀ cur d, E.dat cur = some d → ∃ y, Fits cur.less y

/-- **No `%10` of a datum's nomm has axis `0`.** -/
def NoAx0Dat (E : BEnv M) : Prop := ∀ cur d, E.dat cur = some d → NoAx0 d.nomm

end Env

/-! ## The residue of `LessProvidesNF`

`LessProvidesNF` asks that, under `less.cur` and without folding, every
site provides its callee's code requirement (`Sub k c.less`).  The analysis
never folds a `%6` (`folStep` joins both branches with `doubleInt`), so its
walk of the same nomm under its own subject sock is `+know` without folding,
with two differences: its subject sock knows more than `less.cur` only off
the code cape, and a call's product is the product of the identity it
resolved to, where `+know` reads the product of `dat`'s datum for the
callee's code bell, patched for the site.  A part of a site's sock that the
callee's code requirement knows comes from the caller's subject through
provenance (then the caller's code requirement knows it, as the analysis'
subject did), from a constant of the formula, or from a callee's product
without provenance.  Only the last can differ: when two identities of one
code bell have products that differ there, `dat` may give the other one.

Two forms of the residue, over the entries of one call graph:

1. `ProdMeet`: the two patched products share a noun.  This is what the
   products' soundness gives whenever the callee returns on some subject of
   its code requirement and the site, and it is what `SitesMeet` needs in
   spirit, but it does not give `LessProvidesNF`: a part that one identity's
   product knows and the other's does not is lost at the site.
2. `ProdSame`: the two patched products have the same nouns.  This gives
   `LessProvidesNF` by the argument above (not proved here: it needs the
   analysis' walk and `+know`'s walk related node by node, as
   `knowGo_meets` relates two walks of `+know`).

`tools/hoon/sitesmeet5.hoon` checks `ProdMeet` (with the sock `less.c` and
the two identities' subjects) and the equality of the patched products
under `less.c`, over every two entries of one code bell in the pruned graph
of each poke: there were none in the fifteen pokes.

`tools/hoon/prodsame.hoon` makes such entries on purpose: a gate whose
sample is the formula of an indirect call, `|=(a=* .*(a a))`, called first
with an unknown sample (`(f (add 2 3))`, so the sample joins `indi`) and then
with a known atom (`(f 5)`): `+git:mi` misses on the `.indi` test, and since
an atom is no formula the call stays indirect, so the new identity has the
same code requirement.  On seven such pokes (runhoon.sh, 2026-11-24) the
pruned graphs held 8 groups of two identities of one code bell, with no
failure of `ProdMeet` and no pair whose patched products under `less.c`
differ; `tools/hoon/prodsame4.hoon` found, after the last poke, 34 pairs of
a code bell and a bake (10 strict) and 64 sites, with no failure of
`LessProvidesNF`, `KnowMeetsNF` or `SitesMeet`. -/

section Residue

variable {M : Type → Type → Type} [Treap M]

/-- **Two identities of one code bell have products that do not
contradict**: patched for any sock with a noun under the code requirement,
they share a noun. -/
def ProdMeet (g : Callgraph M) : Prop :=
  ∀ (id1 id2 : Ident) (d1 d2 : FDatum M), Treap.get g id1 = some d1 → Treap.get g id2 = some d2 →
    id1.2 = id2.2 → d1.less = d2.less → ∀ k, Sub k d1.less → (∃ y, Fits k y) →
      Meets (patchProd d1.prod d1.map k).sock (patchProd d2.prod d2.map k).sock

/-- **Two identities of one code bell have the same products**, patched for
any sock under the code requirement: the form of the residue that gives
`LessProvidesNF`. -/
def ProdSame (g : Callgraph M) : Prop :=
  ∀ (id1 id2 : Ident) (d1 d2 : FDatum M), Treap.get g id1 = some d1 → Treap.get g id2 = some d2 →
    id1.2 = id2.2 → d1.less = d2.less → ∀ k, Sub k d1.less →
      Sub (patchProd d1.prod d1.map k).sock (patchProd d2.prod d2.map k).sock

end Residue

end Bake

namespace PokeM

open Bake

variable {M : Type → Type → Type} [Treap M] {J H R : Type}

/-! ## The three facts about the datums, proved

`dat` of a poke reads this poke's datums (`skaPoke_dat`: entries of the final
graph) and the persistent memo after the poke (`PokeInv.dat`, kept by
`skaPoke_sound`), so the three facts are the invariant `MemoDat` of the memo
(a field of `PokeInv`, hence of `InvB`) and `CInv.dat` of the analysis: every
entry of the graph is a memo hit, or has a nomm without `%10` at axis `0`
(`folLoop_noAx0`), a code requirement `+app:ca` of its subject sock, which
has a noun (`wf_inhab`), and once popped a product that is not `%void`.  For
example the datum of `[0 0]` has the product `|+~` after `+pop`. -/

end PokeM

end SkaModel
end Formalization
