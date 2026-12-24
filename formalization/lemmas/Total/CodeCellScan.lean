import lemmas.Ska.IdentCell
import lemmas.Total.ScanLoop

/-!
# The bells of the code table have cell formulas (track CC, run one, 2026-12-23)

THE FACT: a bell with code has a formula that is a cell.  In the Hoon it is the type (`+$  bell  [less=sock
fol=^]`, `+$  memo  (map ^ ..)`); the model's `Bell` holds any noun, so it is a property of what the scan writes.

It is NOT a consequence of the scan's invariant `InvB` (`lemmas/Ska/PokeBake.lean`): `skaPokeB_sound` keeps
`InvB` at any root, an atom formula included.  So it is a predicate of its own, kept by the scan at a root whose
formula is a cell (the scan arm `scanArmX` is `none` at an atom formula since F1 of track ST):

* `CodeCell code`: every bell of the code table has a cell formula;
* `Ana.MemoCells memo` (`lemmas/Ska/IdentCell.lean`, track P): every formula of the persistent memo that has an
  entry is a cell.  THE MEMO IS PART OF THE INDUCTION: a new bell of the table is `[bake fol.c]` of a bell `c` of
  the bake's worklist that has a datum (`finalFold_spec`), worklist bells come from the call sites of nomms (the
  memo's nomms included), and `dat` answers from this poke's datums or from the memo UNDER THE KEY `fol.c`
  (`pokeDat`).  With an entry under an atom key in the memo, a call site at that formula in a memoized nomm would
  give the table a bell with an atom formula.

What was there: `Ana.skaCallgraph_cells` (the identities of the graph, at a root with a cell formula: the root,
the callees `[sock.prod.s [fa fb]]` of `callStep`, the `%he` answer of `+recursive-call` with the same formula),
`Ana.skaPoke_cells` (the new memo).  Here:

* `skaPoke_datsCell`: the datums of the poke are indexed by bells with cell formulas;
* **`skaPokeB_codeCell`**: `+ska-poke` up to the code table keeps `MemoCells` and `CodeCell`, at a root with a
  cell formula.  No `InvB`: the frame bridge asks "the pokes keep `OkX`" from `OkX` of the state before the poke
  only (`Frame.OkKept`);
* **`scanX_codeCell`**: the scan of `%full` keeps both.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.PokeM Formalization.SkaModel.PokeF Formalization.Tarjan

variable {M : Type → Type → Type} [Treap M] {R H : Type}

/-- **Every bell of the code table has a formula that is a cell.** -/
def CodeCell (code : M Bell (VarEntry M)) : Prop :=
  ∀ bl ve, Treap.get code bl = some ve → ∃ f g, bl.fol = Noun.cell f g

theorem codeCell_empty : CodeCell (Treap.empty : M Bell (VarEntry M)) :=
  fun bl ve h => by simp [Treap.get_empty] at h

theorem memoCells_empty : MemoCells (Treap.empty : Memo M) :=
  fun f ms s ent h _ => by simp [Treap.get_empty] at h

/-- **The datums of a poke are indexed by bells with cell formulas**, at a root whose formula is a cell: a key is
`[less.d fol.i]` of an identity `i` of the pruned graph. -/
theorem skaPoke_datsCell {env : Env R} {n : Nat} {root : Ident} {memo : Memo M} {reg : R}
    {r : Callgraph M × M Bell (FDatum M) × Memo M × FDatum M × R} (hr : FCell root)
    (h : skaPoke env n root memo reg = some r) :
    ∀ bl d, Treap.get r.2.1 bl = some d → ∃ f g, bl.fol = Noun.cell f g := by
  unfold skaPoke at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨gr, hg, pruned, hpr, rd, _, rfl⟩ := h
  intro bl d hd
  obtain ⟨i, hi, rfl⟩ := (pokeMemo_spec pruned memo).1 bl d hd
  exact skaCallgraph_cells hr hg i d ((pruneCallgraph_spec hpr).1 i d hi)

/-- **`+ska-poke` up to the code table keeps `MemoCells` and `CodeCell`**, at a root whose formula is a cell.  A
new bell of the table is `[bake fol.c]` of a worklist bell `c` with a datum; the datum is one of this poke
(`skaPoke_datsCell`) or an entry of the new memo under `fol.c` (`skaPoke_cells`). -/
theorem skaPokeB_codeCell (env : Env R) {jet : (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {n : Nat} {bf : BEnv M → Nat} {root : Ident} {L L' : LongB M} {reg reg' : R} {rb : Bell}
    (hr : FCell root) (hm : MemoCells L.memo) (hc : CodeCell L.code)
    (h : skaPokeB env jet fold frozen n bf root L reg = some (rb, L', reg')) :
    MemoCells L'.memo ∧ CodeCell L'.code := by
  unfold skaPokeB at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨pr, dats, memo', rd, reg''⟩, hsk, ⟨baked, vars'⟩, hbg, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  dsimp only at hbg ⊢
  have hm' : MemoCells memo' := skaPoke_cells hr hm hsk
  have hd' : ∀ bl d, Treap.get dats bl = some d → ∃ f g, bl.fol = Noun.cell f g := skaPoke_datsCell hr hsk
  generalize hE : pokeEnv (jet (pokeDat dats memo') reg'') fold frozen L.vars root dats memo' rd = E at hbg
  unfold bakeGraph at hbg
  simp only [Option.bind_eq_some_iff] at hbg
  obtain ⟨st, hloop, hfin⟩ := hbg
  obtain ⟨f1, -, -, -⟩ := finalFold_spec E st _ _ _ _ _ hfin
  refine ⟨hm', fun bl ve hb => ?_⟩
  have hb' : realOf (addCode L.code (newCode L.code baked)) bl = some ve.nomm := by
    simp only [realOf]
    rw [hb]
    rfl
  rw [realOf_add] at hb'
  split at hb'
  · rename_i nb0 hr0
    obtain ⟨ve0, hve0, -⟩ := Option.map_eq_some_iff.mp hr0
    exact hc bl ve0 hve0
  · simp only [Option.map_eq_some_iff] at hb'
    obtain ⟨ve', hve', -⟩ := hb'
    rcases f1 _ ve' hve' with h0 | ⟨e, hel, rfl, d, sites, hd, -⟩
    · simp [Treap.get_empty] at h0
    · have hd2 : pokeDat dats memo' e.1 = some d := by rw [← hE] at hd; exact hd
      show ∃ f g, e.1.fol = Noun.cell f g
      unfold pokeDat at hd2
      split at hd2
      · rename_i d0 hd0
        exact hd' e.1 d0 hd0
      · obtain ⟨ent, hent, -⟩ := Option.map_eq_some_iff.1 hd2
        unfold gutMi Treap.gut at hent
        cases hmm : Treap.get memo' e.1.fol with
        | none => simp [hmm, Treap.get_empty] at hent
        | some ms =>
          simp only [hmm, Option.getD_some] at hent
          exact hm' _ ms _ ent hmm hent

/-- **The scan of `%full` keeps `MemoCells` and `CodeCell`**, at a root whose formula is a cell. -/
theorem scanX_codeCell {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {n : Nat} {bf : BEnv M → Nat} {X : RegsX R} {root : Ident} {L : LongB M} {j : JX M R}
    {hot : H} {r : Bell × LongB M × JX M R × Noun} (hr : FCell root) (hm : MemoCells L.memo)
    (hc : CodeCell L.code) (h : scanX env jet fold frozen n bf X root L j hot = some r) :
    MemoCells r.2.1.memo ∧ CodeCell r.2.1.code := by
  unfold scanX at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨rb, L', reg'⟩, hk, sccs, h1, fl, h2, cole, h4, rfl⟩ := h
  exact skaPokeB_codeCell env hr hm hc hk

/-- **The scan arm of `%full` keeps `MemoCells` and `CodeCell`**: it returns at a cell formula only (F1). -/
theorem scanArmX_codeCell {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB M → JX M R → Nat} {bf : BEnv M → Nat} {X : RegsX R}
    {s f : Noun} {L : LongB M} {j : JX M R} {hot : H} {r : Bell × LongB M × JX M R × Noun}
    (hm : MemoCells L.memo) (hc : CodeCell L.code)
    (h : scanArmX env jet fold frozen fuel bf X s f L j hot = some r) :
    MemoCells r.2.1.memo ∧ CodeCell r.2.1.code := by
  cases f with
  | atom a => rw [scanArmX_atom] at h; cases h
  | cell a b => exact scanX_codeCell ⟨a, b, rfl⟩ hm hc (scanArmX_some h)

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.skaPoke_datsCell
#print axioms Formalization.SkaModel.Total.skaPokeB_codeCell
#print axioms Formalization.SkaModel.Total.scanX_codeCell
#print axioms Formalization.SkaModel.Total.scanArmX_codeCell
