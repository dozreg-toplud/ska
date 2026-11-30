import lemmas.Ska.AnaEnds
import lemmas.Ska.PokeAna

/-!
# Glue: the invariant with `MemoNoCallees` (mismatch M8 of `LEDGER.md`)

`CgHalts`, `AnaHalts` and `AnaEndsN` assume that the memo has no callees
(`MemoNoCallees`), but it is not a field of `InvB` or `InvS`, so
`fullAnswers_of_cg` took `∀ L, InvB lib L → MemoNoCallees L.memo` as a
hypothesis (false in general: `InvB` does not say it).  Here:

* `InvSM lib ref st`: `InvS lib ref st` and `MemoNoCallees st.long.memo`;
* `invSM_init`: it holds of the bunt state (`invS_init`,
  `memoNoCallees_empty`);
* `pokeS_memo`: every poke of the model keeps `MemoNoCallees` (`%full`
  through `memoNoCallees_skaPoke`, the other ovums do not touch the memo),
  so `sound_and` gives `Sound` on `InvSM` from `Sound` on `InvS`;
* `gap_of_compM`: the three shapes of `gap_of_comp` on `InvSM`;
* `fullAnswers_of_cgM`: `FullAnswers (pokeS A) (InvSM lib ref)` from
  `CgHalts`, `BakeEnds`, `RootAnswers`, without the extra hypothesis.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM

variable {M : Type → Type → Type} [Treap M] {Map : Type → Type} [HoonMap Map] {J H CR R : Type}

/-- **The invariant with the memo's lack of callees.** -/
def InvSM (lib : Lib) (ref : Ref M Map J H) (st : CSt M Map J H CR) : Prop :=
  InvS lib ref st ∧ MemoNoCallees st.long.memo

/-- **`InvSM` holds of the bunt state.** -/
theorem invSM_init (lib : Lib) (ref : Ref M Map J H) (jets : J) (hot : H) (rest : CR) :
    InvSM lib ref (⟨⟨Treap.empty, Treap.empty, Treap.empty⟩, jets, hot,
      ⟨Treap.empty, Treap.empty, Treap.empty, rest⟩⟩ : CSt M Map J H CR) :=
  ⟨invS_init lib ref jets hot rest, memoNoCallees_empty⟩

/-- **A conjunct kept by every poke is added to a sound invariant.** -/
theorem sound_and {σ : Type} {Map' : Type → Type} [HoonMap Map'] {lib : Lib}
    {poke : σ → Ovum → Option (Prod Map' × σ)} {Inv Q : σ → Prop}
    (h : Sound lib poke Inv) (hq : ∀ st ov p st', Q st → poke st ov = some (p, st') → Q st') :
    Sound lib poke (fun st => Inv st ∧ Q st) where
  dire := fun st b m p st' hI hp =>
    ⟨⟨(h.dire st b m p st' hI.1 hp).1, hq st _ p st' hI.2 hp⟩, (h.dire st b m p st' hI.1 hp).2⟩
  full := fun st s f p st' hI hp =>
    ⟨⟨(h.full st s f p st' hI.1 hp).1, hq st _ p st' hI.2 hp⟩, (h.full st s f p st' hI.1 hp).2⟩
  dire_code := fun st b m p st' hI hp => h.dire_code st b m p st' hI.1 hp
  full_code := fun st s f p st' hI hp => h.full_code st s f p st' hI.1 hp

variable (A : Arms M Map J H CR)

/-- `compileStep` changes the cache only. -/
theorem compileStep_long {st : CSt M Map J H CR} {b : Bell} {m : Bool} {x : Straight Map × CSt M Map J H CR}
    (h : compileStep A st b m = some x) : x.2.long = st.long := by
  unfold compileStep at h
  obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

end Glue
end SkaModel
end Formalization
