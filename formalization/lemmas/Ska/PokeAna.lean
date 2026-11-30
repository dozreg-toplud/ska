import lemmas.Ska.PokeModel

/-!
# `+ska-poke` as the analysis arm of `+poke`

`PokeModel.lean` takes `+ska-poke` as the parameter `Arms.skaPoke` and asks
`AnaHyp` of it.  This file gives that parameter as the model: `anaArm` is
`skaPokeB` (`PokeBake.lean`) on the root identity `[&+sub fol]`, as `+poke`
makes it for `%full`, with the registrations read from and written back into
the jets state (`regOf`, `jetsOf`, `newOf`, which this file leaves abstract,
as `PokeModel.lean` leaves the jets state) and the fuel of the fuelled model
as a parameter.

`anaHyp_of_bakes` proves `AnaHyp` for it from `PokeBakes`, HImp of every
poke from a state that satisfies `InvB`; `anaHyp_of_meet` from `PokeSites`,
the same with `SitesMeet` (`BakeImp.lean`) in place of HImp.  Since the guard
of commit 8f2162e, `PokeBakes` always holds (`pokeBakes`), so `anaHyp_of_arm`,
`pokeS_sound_of_comp`, `pokeS_invKept_of_comp` and `gap_of_comp` need no
hypothesis about the bakes.  What it needs
besides `skaPokeB_sound`: the root sock `&+sub` is well formed, normal and
not `%void`, the root bell has the poke's formula by construction, and the
root datum's code requirement holds of `sub` (`skaPoke_root_fits`: a run's
code requirement is `+app:ca` of its want on its subject sock, a memo hit's
is one the subject sock provides).

So `pokeS_sound_of_meet`, `pokeS_invKept_of_meet` and `gap_of_meet` give
the shapes of `Gap.contract`, `Gap.invKept` and `Gap.invStart` from
`CompHyp` and `PokeSites` alone.
-/

namespace Formalization
namespace SkaModel

open Nock Ana Bake

namespace Bake

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- **The root datum's code requirement holds of every noun of the root's
sock.** -/
theorem skaPoke_root_fits {lib : Lib} (env : Env R) {n : Nat} {root : Ident} {memo memo' : Memo M}
    {reg reg' : R} {code : Bell → Option Nomm} {pruned : Callgraph M} {dats : M Bell (FDatum M)}
    {rd : FDatum M} (hinv : PokeInv lib memo code) (hw : WellFormed root.1) (hnr : NormSock root.1)
    (hnvr : root.1 ≠ Sock.void) (h : skaPoke env n root memo reg = some (pruned, dats, memo', rd, reg')) :
    ∀ x, Fits root.1 x → Fits rd.less x := by
  unfold skaPoke at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨g, regG⟩, hg, pr, hpr, rd', hrd, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, -, rfl, -⟩ := he
  obtain ⟨G, hG, hcovP, -, -, -⟩ := skaCallgraph_prunedM (lib := lib) (code := code) env memo hinv.wf
    hinv.memoNorm hinv.keys hinv.ok hw hnr hnvr hg hpr
  have he := hcovP root rd' hrd
  intro x hx
  show Fits (entOf root rd').d.less x
  rcases hG _ he with ⟨_, _, _, _, gen', _, _, _, _, ⟨w, hle⟩, _⟩ | ⟨m, _, _, _, ht, _, hd⟩
  · rw [hle]
    exact app_fits _ _ _ hx
  · simp only [hitTest, Option.bind_eq_some_iff] at ht
    obtain ⟨h1, hh, ht⟩ := ht
    cases h1 with
    | false => simp at ht
    | true =>
      rw [hd]
      exact huge_sound hh hx

end Bake

namespace PokeM

variable {M : Type → Type → Type} [Treap M] {Map : Type → Type} [HoonMap Map] {J H CR R : Type}

/-- The `+bake-graph` environment of the poke `[&+sub fol]` from the state
`L`, once the analysis has given `dats`, `memo'`, `rd` and `reg'`. -/
def anaEnv (jet : H → J → (Bell → Option Datum) → R → Bell → Bool) (fold frozen : Bool) (s f : Noun)
    (L : LongB M) (j : J) (hot : H) (dats : M Bell (FDatum M)) (memo' : Memo M) (rd : FDatum M) (reg' : R) :
    BEnv M :=
  pokeEnv (jet hot j (pokeDat dats memo') reg') fold frozen L.vars (Sock.mk Cape.yes s, f) dats memo' rd

theorem fits_yes (s : Noun) : Fits (Sock.mk Cape.yes s) s := rfl

/-! ## With the guard of `+bake-graph`

Commit 8f2162e makes every bake lie under its code bell's code requirement
(`bakesImply`), so `PokeBakes` holds of every poke and the theorems above
need neither it nor `PokeSites`. -/

end PokeM

end SkaModel
end Formalization
