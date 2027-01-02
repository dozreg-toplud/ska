import proofs.Sound.Analysis.HeldPoke
import proofs.Sound.Analysis.KnowMeets

/-!
# The write of `held.long-ska` returns

`+ska-poke` runs `+held-graph` on the map `baked` of `+bake-graph` (`Held.pokeHeld`, `HeldPoke.lean`).  The queue
of `+held-graph` ends on every map (`heldGraph_halts`, `HeldHalt.lean`); what it asks of the map is that no
`%10` of a nomm has the axis 0, where `+slot-held` and `+edit-held` would crash by `(cap 0)`.

* `knowGo_noAx0`: `+know` makes no `%10` at the axis 0 of a nomm that has none (it keeps the axis of a `%10` or
  folds the `%10` away);
* `bakeGraph_noAx0`: so no nomm of `baked` has one, when no nomm of the analysis of the poke has (`NoAx0Dat`,
  `poke_datFacts` of `KnowMeets.lean`);
* **`pokeHeld_some`**: the write of `held` returns whenever the poke up to the code table returns (`skaPokeB`),
  for every `held` before the poke.
-/

namespace Formalization
namespace SkaModel

open Nock Ana Bake

namespace Held

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- **`+know` keeps "no `%10` at the axis 0"**, with or without folding, for every `res`. -/
theorem knowGo_noAx0 (fold : Bool) (dat : Bell → Option Datum) (res : Bell → Sock → Option Bell) :
    ∀ (nm : Nomm), NoAx0 nm → ∀ (sub : Anno) (st : List Site) (r : (Nomm × Anno) × List Site),
      knowGo fold dat res nm sub st = some r → NoAx0 r.1.1 := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro hn sub st r h
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨l, hl, rr, hr, h⟩ := h
    have a := ihp hn.1 _ _ _ hl
    have b := ihq hn.2 _ _ _ hr
    split at h <;> (cases h; first | trivial | exact ⟨a, b⟩)
  | n0 p =>
    intro _ sub st r h
    simp only [knowGo] at h
    split at h
    · cases h; trivial
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨prod, _, rfl⟩ := h
      split <;> trivial
  | n1 p =>
    intro _ sub st r h
    simp only [knowGo, Option.some.injEq] at h
    subst h; trivial
  | n2 p q info ihp ihq =>
    intro hn sub st r h
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, f, hf, h⟩ := h
    have a := ihp hn.1 _ _ _ hs
    have b := ihq hn.2.1 _ _ _ hf
    split at h
    · cases h; exact ⟨a, b, siteNoAx0_none⟩
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, _, v, _, rfl⟩ := h
      exact ⟨a, b, fun _ hj w hw => by cases hj; exact hn.2.2 _ rfl w hw⟩
  | n3 p ih =>
    intro hn sub st r h
    simp only [knowGo, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    have a := ih hn _ _ _ hx
    split <;> first | trivial | exact a
  | n4 p ih =>
    intro hn sub st r h
    simp only [knowGo, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    have a := ih hn _ _ _ hx
    split <;> first | trivial | exact a
  | n5 p q ihp ihq =>
    intro hn sub st r h
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pp, hp, qq, hq, rfl⟩ := h
    have a := ihp hn.1 _ _ _ hp
    have b := ihq hn.2 _ _ _ hq
    split <;> first | trivial | exact ⟨a, b⟩
  | n6 p q r0 ihp ihq ihr =>
    intro hn sub st r h
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨pp, hp, h⟩ := h
    have a := ihp hn.1 _ _ _ hp
    split at h
    · exact ihq hn.2.1 _ _ _ h
    · exact ihr hn.2.2 _ _ _ h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨qq, hq, rr, hr, rfl⟩ := h
      exact ⟨a, ihq hn.2.1 _ _ _ hq, ihr hn.2.2 _ _ _ hr⟩
  | n7 p q ihp ihq =>
    intro hn sub st r h
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pp, hp, qq, hq, rfl⟩ := h
    have a := ihp hn.1 _ _ _ hp
    have b := ihq hn.2 _ _ _ hq
    split <;> first | exact b | exact ⟨a, b⟩
  | n10 ax don rec ihd ihr =>
    intro hn sub st r h
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨dn, hd, rc, hr, h⟩ := h
    split at h
    · cases h; trivial
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨s, _, rfl⟩ := h
      exact ⟨hn.1, ihd hn.2.1 _ _ _ hd, ihr hn.2.2 _ _ _ hr⟩
  | n11s tag q body ih =>
    intro hn sub st r h
    simp only [knowGo, Option.map_eq_some_iff] at h
    obtain ⟨qq, hq, rfl⟩ := h
    have b := ih hn _ _ _ hq
    split <;> exact b
  | n11d tag hh q body ihh ihq =>
    intro hn sub st r h
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨hx, hhh, qq, hq, rfl⟩ := h
    have a := ihh hn.1 _ _ _ hhh
    have b := ihq hn.2 _ _ _ hq
    split <;> first | exact b | exact ⟨a, b⟩
  | n12 p q ihp ihq =>
    intro hn sub st r h
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pp, hp, qq, hq, rfl⟩ := h
    exact ⟨ihp hn.1 _ _ _ hp, ihq hn.2 _ _ _ hq⟩
  | mean p b q body k ihp ihq =>
    intro hn sub st r h
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pp, hp, v, _, qq, hq, rfl⟩ := h
    exact ⟨ihp hn.1 _ _ _ hp, ihq hn.2 _ _ _ hq⟩

/-- **No nomm of `baked` has a `%10` at the axis 0**, when no nomm of the analysis has one. -/
theorem bakeGraph_noAx0 {E : BEnv M} (hn : NoAx0Dat E) {n : Nat}
    {bg : M Bell (VarEntry M) × M Bell (M Bell Unit)} (h : bakeGraph E n = some bg) :
    ∀ b e, Treap.get bg.1 b = some e → NoAx0 e.nomm := by
  unfold bakeGraph at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨st, -, h⟩ := h
  obtain ⟨out, vars⟩ := bg
  intro b e hb
  rcases (finalFold_spec E st _ _ _ _ _ h).1 b e hb with h0 | ⟨x, -, -, d, sites, hd, hk⟩
  · simp [Treap.get_empty] at h0
  · unfold know at hk
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hk
    obtain ⟨r, hr, e1, -⟩ := hk
    rw [← e1]
    exact knowGo_noAx0 _ _ _ _ (hn _ _ hd) _ _ _ hr

/-- **The write of `held.long-ska` returns** whenever the poke up to the code table does, for every `held` before
the poke: `+held-graph` ends on the map `baked` of the poke.  `hn` is `NoAx0Dat` of the environment of the poke's
analysis (`poke_datFacts`). -/
theorem pokeHeld_some {env : Env R} {jet : (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {n : Nat}
    {bf : BEnv M → Nat} {root : Ident} {L : LongB M} {reg : R} {x : Bell × LongB M × R}
    (hn : ∀ r, skaPoke env n root L.memo reg = some r →
      NoAx0Dat (pokeEnv (jet (pokeDat r.2.1 r.2.2.1) r.2.2.2.2) fold frozen L.vars root r.2.1 r.2.2.1 r.2.2.2.1))
    (h : skaPokeB env jet fold frozen n bf root L reg = some x) (held : M Bell (Cape × Cape)) :
    ∃ held', pokeHeld env jet fold frozen n bf root L reg held = some held' := by
  unfold skaPokeB at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, bg, hbg, -⟩ := h
  obtain ⟨hel, hh⟩ := heldFuel_spec
    (pokeEnv (jet (pokeDat r.2.1 r.2.2.1) r.2.2.2.2) fold frozen L.vars root r.2.1 r.2.2.1 r.2.2.2.1).root bg.1
    (bakeGraph_noAx0 (hn r hr) hbg)
  refine ⟨heldAdd hel (newCode L.code bg.1) held, ?_⟩
  unfold pokeHeld
  simp only [hr, Option.bind_some, hbg, hh, Option.map_some]

end Held

end SkaModel
end Formalization
