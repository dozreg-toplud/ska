import lemmas.Compiler.PokeLinkGood

/-!
# `PGood2`: `PGood` with the closure of the table and the cache clauses

P1 (README Gaps 23) needs the table closed (`CodeClosed`: every callee in
`calls` and every `%2` info bell of an entry is a key of `code`), so that
the replay of the SCC loop gives old bells the same flags when the table
grows.  Track K's bridge to `MonoLinkGood` (`PGoodK`, README Gaps 19 (g))
asks for the cache clauses: `sure.cache` and `inl.cache` are maps, `sure`
has the keys of `nary`, `inl` holds nomms of keys of `code`, `sccs` is
`SccsGood` and `nary` is closed under whole SCCs.  Track K's own names
(`SccsGood`, `NaryClosed`, `RInl`) are on its branch, on nouns; these are
the same clauses on the model's values, under new names.

*Checked* (`tools/hoon/invdump.hoon`, output `invdump.txt`): after each of
the 21 `%full` pokes of `sprestdump.hoon`, every clause holds, and
`inl.cache` holds exactly `+inlined` of its bell on the state with
`inl.cache` emptied (a function of the table: track K's `inl`).
*Proved*: `good2_empty` (all clauses at the start, so at `cor`).
*Open*: that `%full` keeps each clause (checked only), and that `%jets`
(`+del-bells`, `+hot-stale`) and `%fast` keep them (not checked).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM

/-- The bells of the `%2` infos of a nomm (the callees `+eval-finalized`
reads the flags of). -/
def nommInfos : Nomm → List Bell
  | .cons p q => nommInfos p ++ nommInfos q
  | .n0 _ => []
  | .n1 _ => []
  | .n2 p q info => nommInfos p ++ nommInfos q ++ (match info with | some i => [i.1] | none => [])
  | .n3 p => nommInfos p
  | .n4 p => nommInfos p
  | .n5 p q => nommInfos p ++ nommInfos q
  | .n6 p q r => nommInfos p ++ nommInfos q ++ nommInfos r
  | .n7 p q => nommInfos p ++ nommInfos q
  | .n10 _ v q => nommInfos v ++ nommInfos q
  | .n11s _ q _ => nommInfos q
  | .n11d _ h q _ => nommInfos h ++ nommInfos q
  | .n12 p q => nommInfos p ++ nommInfos q
  | .mean p _ q _ _ => nommInfos p ++ nommInfos q

/-- **The table is closed**: every callee in `calls` and every `%2` info
bell of an entry is a key. -/
def CodeClosed (code : FinMap Bell (VarEntry FinMap)) : Prop :=
  ∀ b e, FinMap.get code b = some e →
    (∀ c, FinMap.get e.calls c = some () → ∃ e', FinMap.get code c = some e') ∧
    (∀ c ∈ nommInfos e.nomm, ∃ e', FinMap.get code c = some e')

/-- `sccs.cache` is `SccsGood`: an SCC holds its bell, and each member has it. -/
def SccsGoodM (sccs : FinMap Bell (FinMap Bell Unit)) : Prop :=
  ∀ k S, FinMap.get sccs k = some S → FinMap.get S k = some () ∧
    ∀ k', FinMap.get S k' = some () → FinMap.get sccs k' = some S

/-- **`sccs.cache` is closed under `calls`** (N1; K17's `SccsClosed` on the model's maps): a callee
of a key of `code` that has an `sccs` entry has an entry.  CHECKED by execution
(`tools/hoon/sccsclosed.py`).  Kept by `+scc-of` at every bell (`sccOfP_closed`) and, at a state
whose entries are SCCs of keys (`SccsIs`), by a table that grows (`sccsClosedM_code`). -/
def SccsClosedM (code : FinMap Bell (VarEntry FinMap)) (sccs : FinMap Bell (FinMap Bell Unit)) : Prop :=
  ∀ b S e c, FinMap.get sccs b = some S → FinMap.get code b = some e → FinMap.get e.calls c = some () →
    ∃ S', FinMap.get sccs c = some S'

/-- `nary.cache` is closed under whole SCCs of `sccs.cache`. -/
def NaryClosedM (nary : FinMap Bell (Straight (TreapMap mugF))) (sccs : FinMap Bell (FinMap Bell Unit)) : Prop :=
  ∀ k s, FinMap.get nary k = some s → ∃ S, FinMap.get sccs k = some S ∧
    ∀ k', FinMap.get S k' = some () → ∃ s', FinMap.get nary k' = some s'

/-- **The cache clauses**: `inl` and `sure` (raw nouns of the model) are
maps; the keys of `sure` THAT ARE BELLS are those of `nary` (track D1, 2026-12-05: until then the
clause was asked of every key noun, so it also said "every key of `sure.cache` is a bell"; nothing
read that half but the keeper's own leaf, `Glue.DireParts.restKeys` / `DireLeaves.naryKeys`, and no
proved link of the gate gives it: every rest predicate of the SCC files is blind to `sure.cache`);
`inl` holds nomms of keys of `code`; `sccs` and `nary` as above. -/
structure CacheGood (code : FinMap Bell (VarEntry FinMap)) (c : Cache FinMap (TreapMap mugF) (Noun × Noun)) :
    Prop where
  sureMap : IsMap mugF c.rest.2
  sureKeys : ∀ b : Bell, (∃ v, Get c.rest.2 b.toNoun v) ↔ ∃ s : Straight (TreapMap mugF), FinMap.get c.nary b = some s
  inlMap : IsMap mugF c.rest.1
  inlKeys : ∀ kn v, Get c.rest.1 kn v → ∃ (b : Bell) (e : VarEntry FinMap) (nm : Nomm),
    kn = b.toNoun ∧ FinMap.get code b = some e ∧ v = nm.toNoun
  sccs : SccsGoodM c.sccs
  nary : NaryClosedM c.nary c.sccs
  /-- the keys of `mono.cache` are keys of `code` (`%mkey` of `tools/hoon/direoff.hoon`) -/
  monoKeys : ∀ b s, FinMap.get c.mono b = some s → ∃ e, FinMap.get code b = some e
  /-- the keys of `nary.cache` are keys of `code` (`%nkey` of `tools/hoon/direoff.hoon`) -/
  naryKeys : ∀ b s, FinMap.get c.nary b = some s → ∃ e, FinMap.get code b = some e

/-- **`PGood2`**: `PGood`, the closed table, the cache clauses. -/
structure PGood2 (Cls : Straight (TreapMap mugF) → Prop) (st : PSt) : Prop where
  good : PGood Cls st
  closed : CodeClosed st.long.code
  cache : CacheGood st.long.code st.cache

/-- **`PGood2` at the start** (so at `cor`, `cor_enc`). -/
theorem good2_empty (Cls : Straight (TreapMap mugF) → Prop) : PGood2 Cls emptySt where
  good := good_empty Cls
  closed := fun b e h => by
    have : FinMap.get (Treap.empty : FinMap Bell (VarEntry FinMap)) b = none := rfl
    exact absurd (this.symm.trans h) (by simp)
  cache :=
    { sureMap := IsMap.nil
      sureKeys := fun b => by
        constructor
        · rintro ⟨v, hv⟩; exact absurd hv Get_atom
        · rintro ⟨s, h⟩
          have : FinMap.get (Treap.empty : FinMap Bell (Straight (TreapMap mugF))) b = none := rfl
          exact absurd (this.symm.trans h) (by simp)
      inlMap := IsMap.nil
      inlKeys := fun kn v hv => absurd hv Get_atom
      sccs := fun k S h => by
        have : FinMap.get (Treap.empty : FinMap Bell (FinMap Bell Unit)) k = none := rfl
        exact absurd (this.symm.trans h) (by simp)
      nary := fun k s h => by
        have : FinMap.get (Treap.empty : FinMap Bell (Straight (TreapMap mugF))) k = none := rfl
        exact absurd (this.symm.trans h) (by simp)
      monoKeys := fun k s h => by
        have : FinMap.get (Treap.empty : FinMap Bell (Straight (TreapMap mugF))) k = none := rfl
        exact absurd (this.symm.trans h) (by simp)
      naryKeys := fun k s h => by
        have : FinMap.get (Treap.empty : FinMap Bell (Straight (TreapMap mugF))) k = none := rfl
        exact absurd (this.symm.trans h) (by simp) }

end Compiler
end Formalization
